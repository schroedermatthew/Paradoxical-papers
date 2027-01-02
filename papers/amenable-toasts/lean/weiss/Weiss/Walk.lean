import FOne.Base

/-! # A finite walk with decreasing rewards

One token buys either one generator step or one reward. A rewarded visit
must have a smaller slot than every earlier rewarded visit. This encoding
bounds the number of choices at a vertex independently of the row length.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

variable {G X : Type*} [Group G] [MulAction G X]

/-- A walk starting at x using d tokens, collecting k rewards at slots
strictly below s in decreasing order. Identity moves allow idle tokens. -/
def walk (S : Finset G) (hit : X → ℕ → Prop) : ℕ → X → ℕ → ℕ → Prop
  | 0, _, _, k => k = 0
  | d+1, x, s, k =>
      (∃ g ∈ S, walk S hit d (g • x) s k) ∨
      (0 < k ∧ ∃ j < s, hit x j ∧ walk S hit d x j (k-1))

namespace Walk
variable {S : Finset G} {hit : X → ℕ → Prop} {s k d : ℕ} {x : X}

theorem idle (hs : 1 ∈ S) (x : X) (s d : ℕ) :
    walk S hit d x s 0 := by
  induction d with
  | zero => exact rfl
  | succ d ih =>
    rw [walk]; exact .inl ⟨1, hs, by simpa⟩

theorem fuel (w : walk S hit d x s k) : k ≤ d := by
  induction d generalizing k x s with
  | zero => simp [walk] at w; omega
  | succ d ih =>
    rw [walk] at w
    rcases w with ⟨g, _, w⟩ | ⟨_, j, _, _, w⟩
    · exact (ih w).trans (Nat.le_succ _)
    · have := ih w; omega

theorem lengthen (hs : 1 ∈ S) (w : walk S hit d x s k) {D : ℕ} (hd : d ≤ D) :
    walk S hit D x s k := by
  induction hd with
  | refl => exact w
  | step _ ih =>
    rw [walk]
    exact .inl ⟨1, hs, by simpa using ih⟩

theorem later (w : walk S hit d x s k) {t : ℕ} (h : s ≤ t) :
    walk S hit d x t k := by
  induction d generalizing x with
  | zero => exact w
  | succ d ih =>
    rw [walk] at w ⊢
    rcases w with ⟨g,hg,w⟩ | ⟨hk,j,hj,E,w⟩
    · exact .inl ⟨g,hg,ih w⟩
    · exact .inr ⟨hk,j,hj.trans_le h,E,w⟩

theorem earlier (w : walk S hit d x (s+1) k) :
    walk S hit d x s k ∨ (0 < k ∧ 0 < d ∧ walk S hit (d-1) x s (k-1)) := by
  induction d generalizing x with
  | zero => exact .inl w
  | succ d ih =>
    rw [walk] at w
    rcases w with ⟨g,hg,w⟩ | ⟨hk,j,hj,E,w⟩
    · rcases ih w with w' | ⟨hk,hd,w'⟩
      · left; rw [walk]; exact .inl ⟨g,hg,w'⟩
      · refine .inr ⟨hk, Nat.succ_pos _, ?_⟩
        cases d with
        | zero => omega
        | succ d => rw [Nat.succ_sub_one,walk]; exact .inl ⟨g,hg,w'⟩
    · by_cases he : j = s
      · subst j; exact .inr ⟨hk,Nat.succ_pos _,w⟩
      left; rw [walk]; exact .inr ⟨hk,j,by omega,E,w⟩

theorem noSlot (w : walk S hit d x 0 k) : k = 0 := by
  induction d generalizing x with
  | zero => exact w
  | succ d ih =>
    rw [walk] at w
    rcases w with ⟨g,_,w⟩ | ⟨_,j,hj,_⟩
    · exact ih w
    · omega

theorem congr_hit {hit' : X → ℕ → Prop}
    (h : ∀ y j, j < s → (hit y j ↔ hit' y j)) :
    walk S hit d x s k ↔ walk S hit' d x s k := by
  induction d generalizing x s k with
  | zero => simp [walk]
  | succ d ih =>
    rw [walk,walk]
    refine or_congr (exists_congr fun g => and_congr_right fun _ => ih h)
      (and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj =>
        and_congr (h x j hj) (ih fun y i hi => h y i (hi.trans hj)))

theorem map_iff {Y : Type*} [MulAction G Y] (f : X → Y) (hit' : Y → ℕ → Prop)
    (he : ∀ g : G, ∀ x, f (g • x) = g • f x)
    (hc : ∀ y j, j < s → (hit y j ↔ hit' (f y) j)) :
    walk S hit d x s k ↔ walk S hit' d (f x) s k := by
  induction d generalizing x s k with
  | zero => simp [walk]
  | succ d ih =>
    rw [walk,walk]
    refine or_congr (exists_congr fun g => and_congr_right fun _ => ?_)
      (and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj =>
        and_congr (hc x j hj) (ih fun y i hi => hc y i (hi.trans hj)))
    rw [← he]; exact ih hc

section Borel
variable {Y : Type*} [MeasurableSpace Y]

theorem ex {ι : Type*} [Countable ι] {p : ι → Y → Prop}
    (h : ∀ i, MeasurableSet {y | p i y}) : MeasurableSet {y | ∃ i, p i y} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

theorem const (p : Prop) : MeasurableSet { _y : Y | p} := by
  by_cases hp : p <;> simp [hp]

theorem bor [Countable G] (S : Finset G) (a : Y → X → ℕ → Prop)
    (ha : ∀ x j, MeasurableSet {y | a y x j}) (d : ℕ) (x : X) (s k : ℕ) :
    MeasurableSet {y | walk S (a y) d x s k} := by
  induction d generalizing x s k with
  | zero => simp only [walk]; exact const _
  | succ d ih =>
    simp only [walk, Set.ofPred_or, Set.ofPred_and]
    refine MeasurableSet.union ?_ ((const _).inter ?_)
    · apply ex; intro g
      exact (const _).inter (ih (g • x) s k)
    · apply ex; intro j
      exact (const _).inter ((ha x j).inter (ih x j (k-1)))

theorem bor_start [Countable G] [MeasurableSpace X]
    (hm : ∀ g : G, Measurable (fun y : X => g • y))
    (ha : ∀ j, MeasurableSet {y | hit y j}) (d s k : ℕ) :
    MeasurableSet {y | walk S hit d y s k} := by
  induction d generalizing s k with
  | zero => simp only [walk]; exact const _
  | succ d ih =>
    simp only [walk, Set.ofPred_or, Set.ofPred_and]
    refine MeasurableSet.union ?_ ((const _).inter ?_)
    · apply ex; intro g
      exact (const _).inter ((hm g) (ih s k))
    · apply ex; intro j
      exact (const _).inter ((ha j).inter (ih j (k-1)))

end Borel
end Walk
end Weiss
