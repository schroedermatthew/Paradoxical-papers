import Mathlib.Analysis.Normed.Module.FiniteDimension
import Paper8.TowerDefs

/-! Evaluation of an ℓ¹ probability on an arbitrary subset, including
the preimages of quotient towers. No support bound is required. -/

open Finset Set
noncomputable section
namespace Paper8.Tower

variable {Γ : Type} {I : Type} [Fintype I]

abbrev Weights (Γ : Type) := lp (fun _ : Γ => ℝ) 1

def mass (A : Set Γ) (u : Weights Γ) : ℝ := ∑' h, A.indicator u h

private lemma mass_estimate (A : Set Γ) (f g : Γ → ℝ)
    (hf : Summable f) (hg : Summable g) :
    |(∑' h, A.indicator f h) - (∑' h, A.indicator g h)| ≤ ∑' h, |f h - g h| := by
  rw [← (hf.indicator A).tsum_sub (hg.indicator A), ← A.indicator_sub, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (((hf.sub hg).indicator A).norm)).trans ?_
  refine Summable.tsum_le_tsum ?_ (((hf.sub hg).indicator A).norm) (hf.sub hg).abs
  intro h
  by_cases ha : h ∈ A
  · simp [ha]
  · simp [ha, abs_nonneg]

lemma continuous_mass (A : Set Γ) : Continuous (mass A) := by
  suffices LipschitzWith 1 (mass A) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
  exact mass_estimate A u v u.memℓp.summable_of_one v.memℓp.summable_of_one

lemma mass_nonneg (u : Weights Γ) (hu : ∀ h, 0 ≤ u h) (A : Set Γ) :
    0 ≤ mass A u :=
  tsum_nonneg (indicator_nonneg (fun i _ => hu i))

private lemma sum_mass (u : Weights Γ) (A : I → Set Γ) :
    HasSum (fun h => ∑ i, (A i).indicator u h) (∑ i, mass (A i) u) :=
  hasSum_sum fun i _ => (u.memℓp.summable_of_one.indicator (A i)).hasSum

lemma sum_mass_le_one (u : Weights Γ) (hu : ∀ h, 0 ≤ u h) (ht : ∑' h, u h = 1)
    (A : I → Set Γ) (hd : ∀ i j h, h ∈ A i → h ∈ A j → i = j) :
    ∑ i, mass (A i) u ≤ 1 := by
  classical
  rw [← ht]
  refine hasSum_le ?_ (sum_mass u A) u.memℓp.summable_of_one.hasSum
  intro h
  by_cases hm : ∃ i, h ∈ A i
  · obtain ⟨i, hi⟩ := hm
    rw [sum_eq_single_of_mem i (mem_univ _), indicator_of_mem hi]
    intro j _ hj
    exact indicator_of_notMem (fun h' => hj (hd j i h h' hi)) _
  · push Not at hm
    simp [hm, hu h]

lemma large_member {p : ℕ} (hp : 0 < p) (u : Weights Γ) (hu : ∀ h, 0 ≤ u h)
    (ht : ∑' h, u h = 1) (A : Fin p → Set Γ) (hc : ∀ h, ∃ i, h ∈ A i) :
    ∃ i, 1 / (p : ℝ) ≤ mass (A i) u := by
  have hsum : 1 ≤ ∑ i, mass (A i) u := by
    rw [← ht]
    refine hasSum_le ?_ u.memℓp.summable_of_one.hasSum (sum_mass u A)
    intro h
    obtain ⟨i, hi⟩ := hc h
    exact (indicator_of_mem hi (u : Γ → ℝ)).symm.le.trans
      (single_le_sum (f := fun j => (A j).indicator u h)
        (fun _ _ => indicator_nonneg (fun i _ => hu i) h) (mem_univ i))
  by_contra! hs
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hlt : (∑ i, mass (A i) u) < ∑ _ : Fin p, 1 / (p : ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hs i)
  have he : (∑ _ : Fin p, 1 / (p : ℝ)) = 1 := by
    simp [ne_of_gt hp]
  exact (hsum.trans_lt hlt).ne he.symm

lemma move_estimate [Group Γ] (A B : Set Γ) (g : Γ) (u v : Weights Γ)
    (h : ∀ z, z ∈ A ↔ g*z ∈ B) :
    |mass B v - mass A u| ≤ ∑' z, |v (g*z) - u z| := by
  let e := Equiv.mulLeft g
  have he : A = e ⁻¹' B := Set.ext h
  have hv : Summable (v ∘ e) := e.summable_iff.mpr v.memℓp.summable_of_one
  unfold mass
  rw [← e.tsum_eq (B.indicator v), he]
  have hs := mass_estimate (e ⁻¹' B) (v ∘ e) u hv u.memℓp.summable_of_one
  simp only [indicator_comp_right] at hs
  exact hs

end Paper8.Tower
