import Paper7.RecurrentFlowBounds

/-! # Paper 7, §6.4. One uniform score for the finite family of routes -/

noncomputable section
open Set Function Classical Paper7.Threshold
namespace Paper7.Recurrent

structure Family (n k : ℕ) (A : Type) [Fintype A] where
  route : A → Word
  src : A → Z n → ℤ
  meas : ∀ a, Measurable (src a)
  bit : ∀ a x, 0 ≤ src a x ∧ src a x ≤ 1
  starts : ∀ x ∈ freePart n, (∑ a, src a x) = (k : ℤ) + 1
  ends : ∀ x ∈ freePart n, (∑ a, Walk.dest (route a) (src a) x) ≤ (k : ℤ)

namespace Family
open Walk
variable {n k : ℕ} {A : Type} [Fintype A] (P : Family n k A)

def support := Finset.univ.biUnion fun a => used (P.route a)
def budgetSum := ∑ a, budget n (P.route a)
def limit := P.budgetSum + ∑ c ∈ P.support, (plan n (level n c)).height
def mass := ∑ a, (P.route a).length

def total (c : Slot) (q : ℤ) (x : Z n) :=
  ∑ a, field (P.route a) (P.src a) c (q + rise c x) x

theorem off (c : Slot) (hc : c ∉ P.support) (q : ℤ) (x : Z n) :
    P.total c q x = 0 := Finset.sum_eq_zero fun a ha =>
  outside _ _ _ _ _ fun m => hc (Finset.mem_biUnion.mpr ⟨a,ha,m⟩)

theorem small (a : A) : (budget n (P.route a) : ℤ) ≤ P.budgetSum :=
  by
    unfold budgetSum
    exact_mod_cast Finset.single_le_sum (f := fun b => budget n (P.route b))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

theorem extra {c : Slot} (hc : c ∈ P.support) (x : Z n) :
    (P.budgetSum : ℤ) + |rise c x| ≤ P.limit := by
  have h := Finset.single_le_sum (f := fun b => (plan n (level n b)).height)
    (fun _ _ => Nat.zero_le _) hc
  have h' := delta_bound x 1 c
  unfold rise limit
  omega

theorem total_bound (c : Slot) (q : ℤ) (x : Z n) : |P.total c q x| ≤ (P.mass : ℤ) := by
  unfold total mass
  rw [Nat.cast_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    field_bound _ _ (P.bit a) _ _ _)

theorem budget_balance (s : Finset Slot) (hs : P.support ⊆ s)
    (t : ℤ) (x : Z n) (hx : x ∈ freePart n) :
    -(∑ c ∈ s, P.total c (t - rise c x) x) ≤ cutoff k P.limit t := by
  have cov (a : A) : Covers s (P.route a) := by
    intro c hc
    have m : used (P.route a) ⊆ s :=
      fun _ hm => hs (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hm⟩)
    exact ⟨m ((covers_used _ c hc).1),m ((covers_used _ c hc).2)⟩
  simp only [total,sub_add_cancel]
  rw [Finset.sum_comm]
  simp only [balance _ _ s (cov _) t x,Finset.sum_sub_distrib]
  have e : (∑ a, if 0 ≤ t then dest (P.route a) (P.src a) x else 0) ≤ (k : ℤ) := by
    by_cases ht : 0 ≤ t
    · simpa only [ht,ite_true] using P.ends x hx
    · simp [ht]
  by_cases ht : t < (P.limit : ℤ)
  · rw [cutoff,ite_eq_left ht]
    have b : 0 ≤ ∑ a, Walk.base (P.route a) (P.src a) t x := by
      apply Finset.sum_nonneg
      intro a _
      unfold Walk.base
      split
      · exact (P.bit a x).1
      · exact le_rfl
    omega
  · rw [cutoff,ite_eq_right ht]
    have u : (∑ a, Walk.base (P.route a) (P.src a) t x) = (k : ℤ)+1 := by
      rw [← P.starts x hx]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h := (abs_le.mp (bounds (P.route a) x)).2.trans (P.small a)
      have l : P.budgetSum ≤ P.limit := Nat.le_add_right _ _
      unfold Walk.base
      rw [ite_eq_left (show height (P.route a) x ≤ t by omega)]
    omega

def scores : FreeScores n k where
  F := P.total
  R := P.limit
  M := (P.mass : ℤ) + 1
  support := P.support
  borel c q := by
    apply Finset.measurable_sum
    exact fun a _ => measurable_field _ (P.meas a) c _ (measurable_const.add (cont_rise c).measurable)
  pos := by omega
  bound c q x := by have := P.total_bound c q x; omega
  off := P.off
  low c q x h := by
    by_cases m : c ∈ P.support
    · refine Finset.sum_eq_zero fun a _ => field_low _ _ _ _ _ ?_
      have := P.extra m x; have := abs_le.mp (le_refl |rise c x|)
      have := P.small a
      omega
    · exact P.off c m q x
  high c q x h := by
    by_cases m : c ∈ P.support
    · refine Finset.sum_congr rfl fun a _ => field_high _ _ _ _ _ _ ?_ ?_
      all_goals
        have := P.extra m x; have := abs_le.mp (le_refl |rise c x|)
        have := P.small a
        omega
    · rw [P.off c m,P.off c m]
  flip c q x := by
    simp only [total,rise_rev,← Finset.sum_neg_distrib,← sub_eq_add_neg,sub_add_cancel]
    apply Finset.sum_congr rfl
    intro a _
    exact reverse (P.route a) (P.src a) c q x
  balance := P.budget_balance

end Family
end Paper7.Recurrent
