import LampDimension.Winners
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp

/-! # Supplementary. A single winning layer and the count of ineligible centers -/

open Finset
open scoped Classical
noncomputable section
namespace LampDimension.Delays

variable {Z : Type*}

/-- The output may be any minimum in the candidate window. Ties elsewhere
are harmless when there is a unique best center among the contenders. -/
def Chosen (h : ℕ) (priority : Z → ℕ) (C : ℤ → Z) (j : ℤ) :=
  -(h:ℤ) ≤ j ∧ j ≤ h ∧
  ∀ i : ℤ, -(h:ℤ) ≤ i → i ≤ h → priority (C j) ≤ priority (C i)

/-- One singleton in the common interval forces the same winning center
and index q−k in every translated window. -/
theorem forced {s h : ℕ} {J : ℤ → Finset Z} {priority : Z → ℕ} {q : ℤ} {z : Z}
    (lo : -(h:ℤ)+s ≤ q) (hi : q ≤ (h:ℤ)-s) (only : J q = {z})
    (best : ∀ l : ℤ, -(h:ℤ)-s ≤ l → l ≤ (h:ℤ)+s → l ≠ q →
      ∀ w ∈ J l, priority z < priority w)
    {k : ℤ} (kl : -(s:ℤ) ≤ k) (kh : k ≤ s) (C : ℤ → Z)
    (mem : ∀ j : ℤ, -(h:ℤ) ≤ j → j ≤ h → C j ∈ J (j+k))
    {j : ℤ} (winner : Chosen h priority C j) :
    j = q-k ∧ C j = z ∧ (h:ℤ)-j = h-q+k := by
  have selected := mem (q-k) (by omega) (by omega)
  rw [sub_add_cancel,only,mem_singleton] at selected
  have hq : j+k = q := by
    by_contra ne
    obtain ⟨a,b,c⟩ := winner
    have le := c (q-k) (by omega) (by omega)
    rw [selected] at le
    exact (best (j+k) (by omega) (by omega) ne _ (mem j a b)).not_ge le
  have eq : j = q-k := by omega
  exact ⟨eq,by rwa [eq],by omega⟩

def layers (h s : ℕ) := Icc (-(h:ℤ)-s) ((h:ℤ)+s)
def core (h s : ℕ) := Icc (-(h:ℤ)+s) ((h:ℤ)-s)

/-- Count by disjoint layers. A singleton contributes to the risk exactly
when its index lies outside the common interval. -/
def badCount (h s : ℕ) (n : ℤ → ℕ) : ℝ :=
  ∑ i ∈ layers h s, if i ∈ core h s ∧ n i = 1 then 0 else (n i : ℝ)

def surplus (h s : ℕ) (n : ℤ → ℕ) :=
  ∑ i ∈ layers h s, ((n i : ℝ)-1)

theorem outside {h s : ℕ} (le : s ≤ h) :
    (layers h s).card - (core h s).card = 4*s := by
  simp only [layers,core,Int.card_Icc]
  omega

theorem ineligible {h s : ℕ} (le : s ≤ h) (n : ℤ → ℕ)
    (nonempty : ∀ i ∈ layers h s, 0 < n i) :
    badCount h s n ≤ 4*(s:ℝ) + 2*surplus h s n := by
  have sub : core h s ⊆ layers h s := by
    intro i hi
    simp only [core,layers,mem_Icc] at *
    omega
  have count : (∑ i ∈ layers h s, if i ∉ core h s then (1:ℝ) else 0) = 4*s := by
    rw [← sum_filter,← sdiff_eq_filter, sum_const,nsmul_eq_mul,mul_one,
      card_sdiff_of_subset sub,outside le]
    push_cast
    rfl
  unfold badCount surplus
  rw [← count,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have lo : (1:ℝ) ≤ n i := by exact_mod_cast (nonempty i hi)
  by_cases one : n i = 1
  · by_cases u : i ∈ core h s <;> norm_num [u,one]
  have b : (2:ℝ) ≤ n i := by
    have := nonempty i hi
    exact_mod_cast (show 2 ≤ n i by omega)
  by_cases u : i ∈ core h s <;> simp [u,one] <;> linarith

/-- Uniform selection among distinct contender priorities gives this
fraction as the risk of selecting an ineligible center. -/
theorem ineligible_fraction {h s : ℕ} (le : s ≤ h) (n : ℤ → ℕ)
    (nonempty : ∀ i ∈ layers h s, 0 < n i) :
    badCount h s n / (∑ i ∈ layers h s, (n i : ℝ)) ≤
      (4*(s:ℝ) + 2*surplus h s n) / (2*((h:ℝ)+s)+1) := by
  have a : 2*((h:ℝ)+s)+1 ≤ ∑ i ∈ layers h s, (n i : ℝ) := by
    apply le_trans (b := ∑ _i ∈ layers h s, (1:ℝ))
    · rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (show 2*(h+s)+1 ≤ (layers h s).card by
        simp only [layers,Int.card_Icc]; omega)
    exact sum_le_sum fun i hi => by exact_mod_cast (nonempty i hi)
  have b : 0 ≤ badCount h s n := sum_nonneg fun _ _ => by split <;> positivity
  exact div_le_div₀ (b.trans (ineligible le n nonempty)) (ineligible le n nonempty)
    (by positivity) a

/-- Expected excess in one layer for the paper's value of β. -/
theorem excess {ι : Type*} [Fintype ι] {ε : ℝ} (pos : 0 < ε) (half : ε ≤ 1/2)
    (s : ℕ) (d : ι → ℕ) :
    let β := ε / (128*(2*s+1))
    (∑' D, mass β D * ((contenders s d D).card:ℝ)) - 1 ≤ ε/64 := by
  let β := ε / (128*(2*(s:ℝ)+1))
  have hp : 0 < β := by unfold β; positivity
  have a := (expectation hp s d).2
  have eq : β*(2*s+1) = ε/128 := by
    unfold β
    field_simp
  rw [eq] at a
  have c : 0 ≤ ε/128 := by positivity
  have h := Real.abs_exp_sub_one_le (show |ε/128| ≤ 1 by rw [abs_of_nonneg c]; linarith)
  rw [abs_of_nonneg c] at h
  exact (sub_le_sub_right a _).trans ((le_abs_self _).trans (h.trans (by linarith)))

end LampDimension.Delays
