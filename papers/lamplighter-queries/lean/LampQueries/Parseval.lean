import LampQueries.Walsh

/-! # §2. Parseval for an arbitrary finite list of distinct Walsh products -/
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace LampQueries.Walsh

variable {α : Type} (S : Finset α) (D : α → Finset W) (b : α → ℂ)

def poly (x : X) := ∑ i ∈ S, b i * χ (D i) x

theorem int_term (z : ℂ) (A B : Finset W) :
    Integrable (fun x => z * (χ A x * χ B x)) ν := by
  have h := (mχ A).mul (mχ B)
  have e : ∀ x : X, ‖χ A x * χ B x‖ = 1 := by simp [norm_χ]
  exact (unit_int h e).const_mul z

theorem coefficient (E : Finset W) :
    (∫ x, poly S D b x * χ E x ∂ν) = ∑ i ∈ S, if D i = E then b i else 0 := by
  unfold poly
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finsetSum S (fun i _ => int_term _ _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,orthogonal]
  split <;> simp

theorem average : mean (poly S D b) = ∑ i ∈ S, if D i = ∅ then b i else 0 := by
  have eq (x : X) : χ ∅ x = 1 := by simp [χ]
  simpa only [mean,eq,mul_one] using coefficient S D b ∅

theorem pythagoras (inj : Function.Injective D) : square (poly S D b) = ∑ i ∈ S, ‖b i‖^2 := by
  have coeff (i : α) (hi : i ∈ S) : (∫ x, poly S D b x * χ (D i) x ∂ν) = b i := by
    rw [coefficient,sum_eq_single_of_mem i hi]
    · simp
    exact fun j _ ne => ite_eq_right (fun e => ne (inj e))
  have term (j : α) : Integrable (fun x => conj (b j) * (poly S D b x * χ (D j) x)) ν := by
    apply Integrable.const_mul
    unfold poly
    simp_rw [sum_mul,mul_assoc]
    exact integrable_finsetSum _ fun i _ => int_term _ _ _
  have e (x : X) : (↑(‖poly S D b x‖^2) : ℂ) =
      ∑ j ∈ S, conj (b j) * (poly S D b x * χ (D j) x) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold poly
    rw [map_sum,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,conj_χ]
    ring
  apply Complex.ofReal_injective
  rw [square,← integral_complex_ofReal]
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => term i),Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul,coeff i hi,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end LampQueries.Walsh
