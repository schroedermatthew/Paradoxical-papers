import LampQueries.Sampling

/-! # §4. Coefficients and Bessel's inequality for subsets of the spectrum -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries.Walsh

def coeff (f : X → ℂ) (D : Finset W) := ∫ x, f x * χ D x ∂ν

variable {F E : Finset W} {f : X → ℂ} {b : Finset W → ℂ}

theorem coeff_value (e : f = poly F.powerset id b) (D : Finset W) :
    coeff f D = if D ⊆ F then b D else 0 := by
  rw [coeff,e,coefficient]
  by_cases h : D ⊆ F
  · rw [sum_eq_single_of_mem D (mem_powerset.mpr h)]
    · simp [h]
    exact fun d _ n => ite_eq_right n
  rw [ite_eq_right h]
  refine sum_eq_zero fun d hd => ?_
  have ne : d ≠ D := fun a => h (a ▸ mem_powerset.mp hd)
  simp [ne]

theorem absent (loc : Reads F f) (outside : ¬ E ⊆ F) : coeff f E = 0 := by
  obtain ⟨b,e⟩ := expand loc
  rw [coeff_value e,ite_eq_right outside]

theorem bessel (loc : Reads F f) (unit : ∀ x, ‖f x‖ = 1) (S : Finset Sample) :
    ∑ i ∈ S, ‖coeff f i.val‖^2 ≤ 1 := by
  obtain ⟨b,e⟩ := expand loc
  have upper : ∑ i ∈ F.powerset, ‖b i‖^2 = 1 := by
    rw [← pythagoras _ id _ Function.injective_id,← e,square]
    simp [unit]
  let T := S.image Subtype.val
  have eq : (∑ i ∈ S, ‖coeff f i.val‖^2) = ∑ i ∈ T, ‖coeff f i‖^2 :=
    by unfold T; rw [sum_image (Set.injOn_of_injective Subtype.val_injective)]
  rw [eq,← upper]
  apply le_trans (b := ∑ i ∈ T ∩ F.powerset, ‖b i‖^2)
  · apply le_of_eq
    rw [← sum_subset (inter_subset_left : T ∩ F.powerset ⊆ T) (f := fun i => ‖coeff f i‖^2)]
    · refine sum_congr rfl fun d hd => ?_
      rw [coeff_value e,ite_eq_left (mem_powerset.mp (mem_inter.mp hd).2)]
    intro d hd out
    have no : ¬ d ⊆ F := fun p => out (mem_inter.mpr ⟨hd,mem_powerset.mpr p⟩)
    simp [coeff_value e,no]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => sq_nonneg _

theorem Spectrum.value (s : Spectrum F f) (i : Sample) (hi : i ∈ s.S) :
    coeff f i.val = s.b i := by
  have e := coefficient s.S Subtype.val s.b i.val
  rw [sum_eq_single_of_mem i hi,ite_eq_left rfl] at e
  · have empty : ∅ ≠ i.val := i.property.ne_empty.symm
    have z : (∫ x, χ i.val x ∂ν) = 0 := by
      have b := orthogonal ∅ i.val
      rw [ite_eq_right empty] at b
      simpa [χ] using b
    simp_rw [s.repr,sub_mul] at e
    have intf : Integrable (fun x => f x * χ i.val x) ν := by
      have a (x) : f x = poly s.S Subtype.val s.b x + mean f := by rw [s.repr,sub_add_cancel]
      simp_rw [a,add_mul]
      refine Integrable.add ?_ ((unit_int (mχ _) (norm_χ _)).const_mul _)
      unfold poly
      simp_rw [sum_mul,mul_assoc]
      exact integrable_finsetSum _ fun _ _ => int_term _ _ _
    rw [integral_sub intf ((unit_int (mχ _) (norm_χ _)).const_mul _),
      integral_const_mul,z,mul_zero,sub_zero] at e
    exact e
  exact fun j _ n => ite_eq_right fun a => n (Subtype.ext a)

end LampQueries.Walsh
