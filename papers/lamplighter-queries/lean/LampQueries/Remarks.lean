import LampQueries.Summary

/-! # §1. Constant rules, postprocessing and a full binary tree -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries

theorem empty_rank {u : X → ℤ} (h : Reads ∅ u) (x : X) : u (act t x) ≤ u x :=
  (h _ _ (by simp)).le

theorem empty_cycle {m : ℕ} (hm : 2 ≤ m) {p : X → Fin m} (h : Reads ∅ p) (x : X) :
    (p (act t x)).val ≠ ((p x).val + 1) % m := by
  rw [h (act t x) x (by simp)]
  by_cases e : (p x).val + 1 < m
  · rw [Nat.mod_eq_of_lt e]
    omega
  rw [show (p x).val + 1 = m by omega,Nat.mod_self]
  omega

theorem default_answer {α : Type} (d y : α) (o : Option α) (e : o.getD d ≠ y) :
    o ≠ some y := by
  rintro rfl
  exact e rfl

theorem threshold_reads {u : X → ℤ} {F : Finset W} (h : Reads F u) (k : ℤ) :
    Reads F (predBit k ∘ u) := h.comp _

/-- Every address in a prescribed set of 2^q - 1 addresses can be
visited with positive probability in a depth-q tree. -/
theorem full (q : ℕ) {F A : Finset W} (sub : A ⊆ F) (size : A.card + 1 = 2^q) :
    ∃ f : X → Bool, ∃ d, Tree q F f d ∧ ∀ i ∈ A, 0 < d i := by
  induction q generalizing A F with
  | zero =>
    have e : A = ∅ := card_eq_zero.mp (by simpa using size)
    exact ⟨_,_,Tree.leaf _ _ false,by simp [e]⟩
  | succ q ih =>
    rw [pow_succ] at size
    have pos : 0 < 2^q := by positivity
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have a := card_erase_of_mem hi
    obtain ⟨B,b,c⟩ := exists_subset_card_eq
      (show 2^q - 1 ≤ (A.erase i).card by omega)
    have s := erase_subset_erase i sub
    obtain ⟨f,d,l,u⟩ := ih (b.trans s) (by omega)
    have le : A.erase i \ B ⊆ F.erase i := sdiff_subset.trans s
    obtain ⟨g,e,r,v⟩ := ih le (by rw [card_sdiff_of_subset b];omega)
    refine ⟨_,_,Tree.ask (sub hi) l r,?_⟩
    intro j hj
    have p := l.bounds.1 j
    have z := r.bounds.1 j
    unfold visits
    by_cases ne : j = i
    · rw [ite_eq_left ne]
      linarith
    rw [ite_eq_right ne]
    by_cases m : j ∈ B
    · linarith [u j m]
    linarith [v j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,hj⟩,m⟩)]

theorem many (q : ℕ) :
    ∃ (F : Finset W) (f : X → Bool) (d : W → ℝ), F.card + 1 = 2^q ∧
    Tree q F f d ∧ ∀ i ∈ F, 0 < d i := by
  let F := (range (2^q-1)).image fun i : ℕ => T (i:ℤ)
  have size : F.card + 1 = 2^q := by
    have inj : Function.Injective (fun i : ℕ => T (i:ℤ)) := by
      intro i j e
      exact_mod_cast (show (i:ℤ) = j by exact congrArg (fun x : W => x.height) e)
    rw [show F.card = 2^q-1 by unfold F; rw [card_image_of_injective _ inj,card_range]]
    have : 0 < 2^q := by positivity
    omega
  obtain ⟨f,d,t,h⟩ := full q (Subset.refl F) size
  exact ⟨F,f,d,size,t,h⟩

theorem possible {α : Type} {q : ℕ} {F : Finset W} {f : X → α} {d : W → ℝ}
    (t : Tree q F f d) : ∃ A : Finset W, A.card + 1 ≤ 2^q ∧ ∀ i, 0 < d i → i ∈ A := by
  induction t with
  | leaf q _ _ => exact ⟨∅,by simp; exact Nat.one_le_pow _ _ (by decide),by simp⟩
  | @ask q F i f g d e m a b l r =>
    obtain ⟨U,u,x⟩ := l
    obtain ⟨V,v,y⟩ := r
    refine ⟨insert i (U ∪ V),?_,?_⟩
    · have h := card_insert_le i (U ∪ V)
      have k := card_union_le U V
      rw [pow_succ]
      omega
    intro j hj
    by_contra s
    simp only [mem_insert,mem_union,not_or] at s
    have l := le_of_not_gt (mt (x j) s.2.1)
    have r := le_of_not_gt (mt (y j) s.2.2)
    rw [visits,ite_eq_right s.1] at hj
    linarith

open Strategy Random
open scoped ENNReal

/-- The cost is at most b precisely when every query in the run has
length at most b. In particular a run without queries has cost zero. -/
theorem radius_iff {Ω α : Type} {P : Ω → Strategy α} {z : Ω × X} {k : ℕ} {y : α}
    (r : Run z.2 Set.univ (P z.1) k y) (b : ℕ) :
    R P z ≤ b ↔ Run z.2 (inner (b+1)) (P z.1) k y := by
  constructor
  · intro le
    by_contra bad
    have e : z ∈ leaves P (inner (b+1)) := ⟨k,y,r,bad⟩
    have h : ((b+1:ℕ):ℝ≥0∞) ≤ R P z := by
      refine le_iSup_of_le (b+1) ?_
      rw [Set.indicator_of_mem e]
    exact (Nat.not_succ_le_self b) (by exact_mod_cast h.trans le)
  intro s
  rw [← ENNReal.ofReal_natCast]
  exact cost_R s (fun i hi => Nat.cast_le.mpr (Nat.le_of_lt_succ hi))

end LampQueries
