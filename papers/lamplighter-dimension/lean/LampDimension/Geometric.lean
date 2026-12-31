import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # §3. Independent, untruncated geometric delays on finitely many centers -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace LampDimension.Delays

variable {ι : Type*} [Fintype ι] {β : ℝ}

def atom (β : ℝ) (k : ℕ) := (1-Real.exp (-β))*Real.exp (-β)^k

theorem atom_nonneg (pos : 0 < β) (k : ℕ) : 0 ≤ atom β k :=
  mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (pow_nonneg (Real.exp_pos _).le _)

theorem unit_mass (pos : 0 < β) : HasSum (atom β) 1 := by
  have h : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have s := (hasSum_geometric_of_lt_one (Real.exp_pos _).le h).mul_left (1-Real.exp (-β))
  rwa [mul_inv_cancel₀ (sub_pos.mpr h).ne'] at s

theorem atom_add (β : ℝ) (n j : ℕ) :
    atom β (n+j) = atom β n * Real.exp (-(β*j)) := by
  unfold atom
  rw [pow_add,mul_assoc,show -(β*j) = (j:ℝ)*(-β) by ring,Real.exp_natCast_mul]

/-- The tail from j onward is exactly exp(−βj). -/
theorem tail (pos : 0 < β) (j : ℕ) :
    HasSum (fun n => atom β (n+j)) (Real.exp (-(β*j))) := by
  simp_rw [atom_add]
  simpa only [one_mul] using (unit_mass pos).mul_right (Real.exp (-(β*j)))

def mass (β : ℝ) (D : ι → ℕ) := ∏ i, atom β (D i)

theorem mass_nonneg (pos : 0 < β) (D : ι → ℕ) : 0 ≤ mass β D :=
  prod_nonneg fun _ _ => atom_nonneg pos _

def cube (ι : Type*) [Fintype ι] (n : ℕ) := Fintype.piFinset (fun _ : ι => range n)

theorem cube_exhausts (ι : Type*) [Fintype ι] : Tendsto (cube ι) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  change ∀ᶠ n in atTop, ∀ ⦃D⦄, D ∈ S → D ∈ cube ι n
  apply (eventually_all_finite S.finite_toSet).mpr
  intro D _
  simp only [cube,Fintype.mem_piFinset,mem_range]
  exact eventually_all.mpr fun i => eventually_gt_atTop (D i)

theorem cubes (pos : 0 < β) (ι : Type*) [Fintype ι] :
    Tendsto (fun n => ∑ D ∈ cube ι n, mass β D) atTop (𝓝 1) := by
  have h (n : ℕ) : ∑ D ∈ cube ι n, mass β D =
      (∑ k ∈ range n, atom β k) ^ Fintype.card ι := by
    rw [show ∑ D ∈ cube ι n, mass β D = ∏ _i : ι, ∑ k ∈ range n, atom β k from
      sum_prod_piFinset (range n) (fun _i : ι => atom β)]
    simp
  simp_rw [h]
  simpa using (unit_mass pos).tendsto_sum_nat.pow (Fintype.card ι)

theorem finite_bound (pos : 0 < β) (S : Finset (ι → ℕ)) : ∑ D ∈ S, mass β D ≤ 1 := by
  apply ge_of_tendsto (cubes pos ι)
  filter_upwards [(cube_exhausts ι).eventually (eventually_ge_atTop S)] with n hn
  exact sum_le_sum_of_subset_of_nonneg hn fun D _ _ => mass_nonneg pos D

/-- No cutoff is needed for the product probability. -/
theorem total (pos : 0 < β) : HasSum (mass β : (ι → ℕ) → ℝ) 1 := by
  refine hasSum_of_subseq_of_summable ?_ (cube_exhausts ι) (cubes pos ι)
  simp only [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg pos _)]
  exact summable_of_sum_le (fun D => mass_nonneg pos D) (finite_bound pos)

end LampDimension.Delays
