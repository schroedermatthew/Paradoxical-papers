import Paper9.EmbedIndex

/-! §8.4, Lemma 27. The priority of a state is computed from
finite sets recursively on the state's enumeration number. At the
first state with number at least the initial stabilizer's number,
all earlier states had smaller numbers. Injectivity bounds the
length of this prefix. The priority set includes every possible
stabilizer after such a prefix. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {S : Type} [Countable S]

def idx (a : S) : ℕ := (Countable.exists_injective_nat S).choose a

theorem idx_inj : Function.Injective (idx (S := S)) :=
  (Countable.exists_injective_nat S).choose_spec

def seg (n : ℕ) : Finset S :=
  ((Set.finite_Iio n).preimage (idx_inj.injOn (s := _))).toFinset

@[simp] theorem mem_seg {n : ℕ} {a : S} : a ∈ seg n ↔ idx a < n := by
  rw [seg, Set.Finite.mem_toFinset]
  rfl

structure Moves (S : Type) where
  post : S → S → Finset S
  jump : S → S → S

namespace Moves
variable (p : Moves S)

def after (n : ℕ) (T : Finset S) : Finset S :=
  (seg n).biUnion fun H => T.biUnion (p.post H)

def reach (n : ℕ) (U : Finset S) : ℕ → Finset S
  | 0 => seg (n+1)
  | j+1 =>
    let T := reach n U j
    T ∪ (p.after n T).biUnion fun W => (U ∪ seg (idx W + 1)).image fun K => p.jump K W

def pool : ℕ → Finset S
  | 0 => ∅
  | n+1 =>
    let U := pool n
    U ∪ p.after (n+1) (p.reach n U n)

theorem mono : Monotone p.pool :=
  monotone_nat_of_le_succ fun n => by simp only [pool]; exact fun a ha => mem_union_left _ ha

def priority (H : S) := p.pool (idx H + 1)

def Step (H Z Z' : S) : Prop :=
  ∃ W ∈ p.post H Z, W ∉ p.priority H ∧
    ∃ K, (K ∈ p.priority H ∨ idx K ≤ idx W) ∧ Z' = p.jump K W

theorem advance {n i : ℕ} {H Z Z' : S} (a : idx H < n)
    (h : p.Step H Z Z') (b : Z ∈ p.reach n (p.pool n) i) :
    Z' ∈ p.reach n (p.pool n) (i+1) := by
  obtain ⟨W,hw,_,K,hk,rfl⟩ := h
  have hw' : W ∈ p.after n (p.reach n (p.pool n) i) :=
    mem_biUnion.mpr ⟨_,mem_seg.mpr a,mem_biUnion.mpr ⟨_,b,hw⟩⟩
  have hk' : K ∈ p.pool n ∪ seg (idx W + 1) := by
    apply mem_union.mpr
    exact hk.imp (fun e => p.mono a e) (fun e => mem_seg.mpr (by omega))
  rw [reach]
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,hw',mem_image_of_mem _ hk'⟩)

theorem no_path (H Z : ℕ → S) (inj : Function.Injective H)
    (steps : ∀ i, p.Step (H i) (Z i) (Z (i+1))) : False := by
  let a := idx (Z 0)
  have ex : ∃ i, a ≤ idx (H i) := by
    by_contra h
    push Not at h
    have b := card_le_card_of_injOn (s := range (a+1)) (t := range a)
      (idx ∘ H) (fun i _ => mem_range.mpr (h i)) (idx_inj.comp inj).injOn
    simp at b
  let j := Nat.find ex
  let n := idx (H j)
  have low (i : ℕ) (hi : i < j) : idx (H i) < n :=
    lt_of_lt_of_le (lt_of_not_ge (Nat.find_min ex hi)) (Nat.find_spec ex)
  have jl : j ≤ n := by
    have b := card_le_card_of_injOn (s := range j) (t := range n)
      (idx ∘ H) (fun i hi => mem_range.mpr (low i (mem_range.mp hi))) (idx_inj.comp inj).injOn
    simpa only [card_range] using b
  have b (i : ℕ) (hi : i ≤ j) : Z i ∈ p.reach n (p.pool n) i := by
    induction i with
    | zero =>
      rw [reach,mem_seg]
      exact Nat.lt_succ_of_le (Nat.find_spec ex)
    | succ i ih => exact p.advance (low i hi) (steps i) (ih (by omega))
  have m : Monotone (p.reach n (p.pool n)) :=
    monotone_nat_of_le_succ fun i => by simp only [reach]; exact fun a ha => mem_union_left _ ha
  obtain ⟨W,hw,hn,_⟩ := steps j
  apply hn
  rw [priority,pool]
  exact mem_union_right _ (mem_biUnion.mpr ⟨H j,mem_seg.mpr (Nat.lt_succ_self _),
    mem_biUnion.mpr ⟨_,m jl (b j le_rfl),hw⟩⟩)

end Moves
end Paper9.Embed
