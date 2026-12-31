import Paper4.BlockFour
import Paper4.BlockFive

/-!
# Paper 4: Lemma 6 (rational rotations in every dimension)
-/

namespace Paper4

open Quaternion FreeGroup Matrix
open scoped RealInnerProductSpace

section Rational

/-- The rational numbers as a subfield of the real numbers. -/
noncomputable def ratK : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem cast_mem_ratK (q : ℚ) : (q : ℝ) ∈ ratK := ⟨q, rfl⟩

theorem mem_ratPoints_iff {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} : x ∈ ratPoints ι ↔ ∀ i, x i ∈ ratK :=
  ⟨fun h i => let ⟨q, hq⟩ := h i; ⟨q, hq.symm⟩, fun h i => let ⟨q, hq⟩ := h i; ⟨q, hq.symm⟩⟩

theorem two_mem_ratK : (2 : ℝ) ∈ ratK := by simp

theorem rotM_mem_ratK {q : ℍ[ℝ]} (h0 : q.re ∈ ratK) (h1 : q.imI ∈ ratK) (h2 : q.imJ ∈ ratK) (h3 : q.imK ∈ ratK)
    (i j : Fin 3) : rotM q i j ∈ ratK := by
  have t := two_mem_ratK
  fin_cases i <;> fin_cases j
  · exact sub_mem (sub_mem (add_mem (pow_mem h0 2) (pow_mem h1 2)) (pow_mem h2 2)) (pow_mem h3 2)
  · exact mul_mem t (sub_mem (mul_mem h1 h2) (mul_mem h0 h3))
  · exact mul_mem t (add_mem (mul_mem h1 h3) (mul_mem h0 h2))
  · exact mul_mem t (add_mem (mul_mem h1 h2) (mul_mem h0 h3))
  · exact sub_mem (add_mem (sub_mem (pow_mem h0 2) (pow_mem h1 2)) (pow_mem h2 2)) (pow_mem h3 2)
  · exact mul_mem t (sub_mem (mul_mem h2 h3) (mul_mem h0 h1))
  · exact mul_mem t (sub_mem (mul_mem h1 h3) (mul_mem h0 h2))
  · exact mul_mem t (add_mem (mul_mem h2 h3) (mul_mem h0 h1))
  · exact add_mem (sub_mem (sub_mem (pow_mem h0 2) (pow_mem h1 2)) (pow_mem h2 2)) (pow_mem h3 2)

theorem symM_mem_ratK {x : EuclideanSpace ℝ (Fin 5)} (h : ∀ i, x i ∈ ratK) (i j : Fin 3) : symM x i j ∈ ratK := by
  have t : (-2 : ℝ) ∈ ratK := neg_mem two_mem_ratK
  fin_cases i <;> fin_cases j
  · exact sub_mem (add_mem (sub_mem (h 0) (h 2)) (h 3)) (h 4)
  · exact sub_mem (sub_mem (h 1) (h 2)) (h 3)
  · exact sub_mem (add_mem (h 1) (h 2)) (h 4)
  · exact sub_mem (sub_mem (h 1) (h 2)) (h 3)
  · exact add_mem (sub_mem (add_mem (h 0) (h 2)) (h 3)) (h 4)
  · exact add_mem (add_mem (h 1) (h 3)) (h 4)
  · exact sub_mem (add_mem (h 1) (h 2)) (h 4)
  · exact add_mem (add_mem (h 1) (h 3)) (h 4)
  · exact mul_mem t (h 0)

theorem coM_mem_ratK {M : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, M i j ∈ ratK) (i : Fin 5) : coM M i ∈ ratK := by
  have t := two_mem_ratK
  have t' : (-2 : ℝ) ∈ ratK := neg_mem two_mem_ratK
  have t3 : (3 : ℝ) ∈ ratK := by simp
  have t6 : (6 : ℝ) ∈ ratK := by simp
  fin_cases i
  · exact div_mem (neg_mem (h 2 2)) t
  · exact div_mem (add_mem (add_mem (h 0 1) (h 0 2)) (h 1 2)) t3
  · exact div_mem (add_mem (sub_mem (add_mem (mul_mem t' (h 0 1)) (mul_mem t (h 0 2))) (h 0 0)) (h 1 1)) t6
  · exact div_mem (sub_mem (add_mem (add_mem (mul_mem t' (h 0 1)) (mul_mem t (h 1 2))) (h 0 0)) (h 1 1)) t6
  · exact div_mem (add_mem (sub_mem (add_mem (mul_mem t' (h 0 2)) (mul_mem t (h 1 2))) (h 0 0)) (h 1 1)) t6

theorem mul_mem_ratK {M N : Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ i j, M i j ∈ ratK) (hN : ∀ i j, N i j ∈ ratK) (i j : Fin 3) :
    (M * N) i j ∈ ratK := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

/-- The block of dimension five is rational. -/
theorem block5_ratPart : block5.RatPart := by
  have he : ∀ i, (!₂[1 / 2, 0, -1 / 2, 1 / 2, -1 / 2] : EuclideanSpace ℝ (Fin 5)) i ∈ ratK := by
    have h2 : (1 / 2 : ℝ) ∈ ratK := by simp
    have h3 : (-1 / 2 : ℝ) ∈ ratK := by simpa using cast_mem_ratK (-1 / 2)
    intro i
    fin_cases i
    · exact h2
    · exact zero_mem _
    · exact h3
    · exact h2
    · exact h3
  refine ⟨fun g x hx => ?_, mem_ratPoints_iff.2 he, mem_ratPoints_iff.2 fun i => ?_⟩
  · rw [mem_ratPoints_iff] at hx ⊢
    obtain ⟨p, hp⟩ := psiU_mem_ratQ (fun k => cond k 2 1) g
    have hR : ∀ i j, rotM (qval (psiU (fun k => cond k 2 1) g)) i j ∈ ratK := by
      rw [hp]
      exact rotM_mem_ratK (cast_mem_ratK _) (cast_mem_ratK _) (cast_mem_ratK _) (cast_mem_ratK _)
    exact coM_mem_ratK (mul_mem_ratK (mul_mem_ratK hR (symM_mem_ratK hx)) fun i j => hR j i)
  · refine mul_mem ?_ (he i)
    simpa using cast_mem_ratK (-239 / 625)

end Rational

namespace RotationData

section Step

variable {ι : Type*} [Fintype ι]

/-- **The choice of the exponent.** The numbers `2 cos (2 N θ)` are different for different `N`. So one of them is not an eigenvalue of
`b + b⁻¹`. -/
theorem exists_exponent (S : RotationData (EuclideanSpace ℝ ι)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w, S.b w + S.b.symm w = (2 * Real.cos (2 * N * theta)) • w → w = 0 := by
  let T : Module.End ℝ (EuclideanSpace ℝ ι) :=
    (S.b.toLinearEquiv : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) + (S.b.symm.toLinearEquiv : _ →ₗ[ℝ] _)
  have hinf : (Set.range fun N : ℕ => 2 * Real.cos (2 * (N + 1 : ℕ) * theta)).Infinite :=
    Set.infinite_range_of_injective fun N M h => cos_theta_injective (mul_left_cancel₀ two_ne_zero h)
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hinf.exists_notMem_finite (Module.End.finite_hasEigenvalue T)
  refine ⟨N + 1, by omega, fun w hw => ?_⟩
  by_contra hw0
  exact hN (Module.End.hasEigenvalue_of_hasEigenvector (x := w) ⟨Module.End.mem_eigenspace_iff.2 hw, hw0⟩)

theorem exists_sum_three {S : RotationData (EuclideanSpace ℝ ι)} (hS : S.Strong) (hQ : S.RatPart) :
    ∃ S' : RotationData (EuclideanSpace ℝ (ι ⊕ Fin 3)), S'.Strong ∧ S'.RatPart := by
  obtain ⟨N, hN, h⟩ := S.exists_exponent
  exact ⟨S.sum (block3 N), hS.sum (block3_strong hN) (fun _ => block3_add_symm) h, hQ.sum block3_ratPart⟩

end Step

theorem exists_add_three {n : ℕ} (h : ∃ S : RotationData (EuclideanSpace ℝ (Fin n)), S.Strong ∧ S.RatPart) :
    ∃ S : RotationData (EuclideanSpace ℝ (Fin (n + 3))), S.Strong ∧ S.RatPart := by
  obtain ⟨S, hS, hQ⟩ := h
  obtain ⟨S', hS', hQ'⟩ := exists_sum_three hS hQ
  exact ⟨S'.reindex finSumFinEquiv, hS'.reindex _, hQ'.reindex _⟩

/-- **Lemma 6.** In every dimension `n ≥ 3` there are two rational rotations and two rational points on the axis of the first
one with the properties that the construction needs. -/
theorem exists_strong {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : RotationData (EuclideanSpace ℝ (Fin n)), S.Strong ∧ S.RatPart := by
  have h : ∀ k : ℕ, (∃ S : RotationData (EuclideanSpace ℝ (Fin (3 * k + 3))), S.Strong ∧ S.RatPart) ∧
      (∃ S : RotationData (EuclideanSpace ℝ (Fin (3 * k + 4))), S.Strong ∧ S.RatPart) ∧
      (∃ S : RotationData (EuclideanSpace ℝ (Fin (3 * k + 5))), S.Strong ∧ S.RatPart) := by
    intro k
    induction k with
    | zero => exact ⟨⟨block3 1, block3_strong le_rfl, block3_ratPart⟩, ⟨block4, block4_strong, block4_ratPart⟩,
        ⟨block5, block5_strong, block5_ratPart⟩⟩
    | succ k ih => exact ⟨exists_add_three ih.1, exists_add_three ih.2.1, exists_add_three ih.2.2⟩
  obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 3 ∨ n = 3 * k + 4 ∨ n = 3 * k + 5 := ⟨(n - 3) / 3, by omega⟩
  rcases hk with rfl | rfl | rfl
  · exact (h k).1
  · exact (h k).2.1
  · exact (h k).2.2

/-- **Lemma 6** in the form in which it is used. -/
theorem exists_good {n : ℕ} (hn : 3 ≤ n) : ∃ S : RotationData (EuclideanSpace ℝ (Fin n)), S.Good ∧ S.Rational := by
  obtain ⟨S, hS, hQ⟩ := exists_strong hn
  exact ⟨S, hS.good, hS.rational hQ⟩

end RotationData

end Paper4
