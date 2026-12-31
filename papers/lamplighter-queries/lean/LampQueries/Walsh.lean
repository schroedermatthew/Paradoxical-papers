import LampQueries.Output
import Mathlib.Probability.Independence.Integration

/-! # §2. The Walsh products on independent fair bits -/
open LampSpeed.Phase Finset MeasureTheory ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace LampQueries.Walsh

def bit (b : Bool) : ℂ := if b then -1 else 1
def χ (D : Finset W) (x : X) := ∏ i ∈ D, bit (x i)

theorem mχ (D : Finset W) : Measurable (χ D) :=
  Finset.measurable_fun_prod D (fun i _ => (measurable_of_finite bit).comp (measurable_pi_apply i))

theorem norm_χ (D : Finset W) (x : X) : ‖χ D x‖ = 1 := by
  rw [χ,norm_prod]
  exact prod_eq_one fun i _ => by unfold bit; split <;> simp

theorem conj_χ (D : Finset W) (x : X) : conj (χ D x) = χ D x := by
  unfold χ
  rw [map_prod]
  exact prod_congr rfl fun i _ => by unfold bit; split <;> simp

theorem sq_χ (D : Finset W) (x : X) : χ D x * χ D x = 1 := by
  conv_lhs => rhs; rw [← conj_χ D x]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_χ]
  simp

theorem bit_mean (i : W) : (∫ x : X, bit (x i) ∂ν) = 0 := by
  let u := uniformOn (Set.univ : Set Bool)
  have e : Measure.map (fun x : X => x i) ν = u := Measure.infinitePi_map_eval (fun _ => u) i
  have m : Measurable bit := measurable_of_finite _
  rw [← integral_map (measurable_pi_apply i).aemeasurable m.aestronglyMeasurable,e]
  have h : Integrable bit u := by
    apply (integrable_const (μ := u) (1:ℝ)).mono m.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun b => by cases b <;> simp [bit]
  rw [integral_fintype h,Fintype.sum_bool]
  simp only [measureReal_def,u,uniformOn_univ]
  simp [bit]

theorem factors (D : Finset W) (f : W → Bool → ℂ) :
    (∫ x : X, ∏ i ∈ D, f i (x i) ∂ν) = ∏ i ∈ D, ∫ x : X, f i (x i) ∂ν := by
  have ind : iIndepFun (fun i (x : X) => x i) ν :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  have h := (ind.precomp (g := fun i : D => i.val) Subtype.val_injective).integral_fun_prod_comp
    (f := fun i : D => f i.val) (fun i => (measurable_pi_apply _).aemeasurable)
    (fun i => (measurable_of_finite _).aestronglyMeasurable)
  rw [← Finset.prod_attach D (fun i => ∫ x : X, f i (x i) ∂ν)]
  convert h using 1
  congr 1
  funext x
  exact (prod_attach D (fun i => f i (x i))).symm
  rfl

theorem off {D E : Finset W} {i : W} (hd : i ∈ D) (he : i ∉ E) :
    (∫ x, χ D x * χ E x ∂ν) = 0 := by
  let g := fun j (b : Bool) =>
    (if j ∈ D then bit b else 1) * (if j ∈ E then bit b else 1)
  have eq (x : X) : χ D x * χ E x = ∏ j ∈ D ∪ E, g j (x j) := by
    unfold χ g
    rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,
      inter_eq_right.mpr subset_union_left,inter_eq_right.mpr subset_union_right]
  simp_rw [eq]
  rw [factors]
  refine prod_eq_zero (mem_union_left E hd) ?_
  simpa [g,hd,he] using bit_mean i

theorem orthogonal (D E : Finset W) :
    (∫ x, χ D x * χ E x ∂ν) = if D = E then 1 else 0 := by
  by_cases e : D = E
  · subst E
    simp [sq_χ]
  rw [ite_eq_right e]
  by_cases h : D ⊆ E
  · obtain ⟨i,hi,miss⟩ := not_subset.mp (fun k => e (Subset.antisymm h k))
    simp_rw [mul_comm (χ D _)]
    exact off hi miss
  obtain ⟨i,hi,miss⟩ := not_subset.mp h
  exact off hi miss

end LampQueries.Walsh
