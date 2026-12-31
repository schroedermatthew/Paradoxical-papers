import LampSpeed.Strip
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Finiteness.Prod

/-! The cyclic quotient in §2 and the free-plus-torsion example in §1. -/

open Finset LaurentPolynomial
namespace LampSpeed.Strip

abbrev Cyclic (Q : R) := R ⧸ Ideal.span ({Q} : Set R)

theorem kills_cyclic (Q : R) (x : Cyclic Q) : Q • x = 0 := by
  unfold Cyclic at x
  refine (Algebra.smul_def Q x).trans ?_
  rw [Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q), zero_mul]

theorem rank_cyclic (Q : R) (hQ : Q ≠ 0) : rank (Cyclic Q) = 0 := by
  by_contra h
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := Cyclic Q)
    (show 1 ≤ rank (Cyclic Q) from Nat.pos_of_ne_zero h)
  exact hQ (hf.smul_left_injective 0 ((kills_cyclic Q _).trans (zero_smul R _).symm))

/-- Projecting to the free factor preserves independence. Multiply any
candidate relation by Q to kill its second component. -/
theorem rank_free_cyclic (b : ℕ) (Q : R) (hQ : Q ≠ 0) :
    rank ((Fin b → R) × Cyclic Q) = b := by
  apply Nat.le_antisymm
  · let N := (Fin b → R) × Cyclic Q
    obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := N)
      (show rank N ≤ Module.finrank R N from le_rfl)
    have hp : LinearIndependent R (fun i => (f i).1) := by
      apply Fintype.linearIndependent_iff.mpr
      intro w hw i
      have hz : (∑ j, (Q * w j) • f j) = 0 := by
        simp only [mul_smul, ← smul_sum]
        refine Prod.ext ?_ ?_
        · rw [Prod.smul_fst, Prod.fst_sum, Prod.fst_zero]
          change Q • (∑ j, w j • (f j).1) = 0
          rw [hw, smul_zero]
        · rw [Prod.smul_snd, Prod.snd_zero]
          exact kills_cyclic Q _
      exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hf) _ hz i)).resolve_left hQ
    simpa only [Fintype.card_fin, Module.finrank_fin_fun] using hp.fintype_card_le_finrank
  · have h := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.inl_injective (R := R) (M := Fin b → R) (M₂ := Cyclic Q))
    rwa [Module.finrank_fin_fun] at h

/-- Divide off the trailing power after clearing the negative exponents. -/
theorem normalize_laurent (Q : R) (hQ : Q ≠ 0) :
    ∃ (P : Polynomial ℤ) (t : ℤ), P.toLaurent = Q * T t ∧ P.coeff 0 ≠ 0 := by
  obtain ⟨s,F,hF⟩ := exists_T_pow Q
  have h : F ≠ 0 := Polynomial.toLaurent_ne_zero.mp
    (hF ▸ mul_ne_zero hQ (isUnit_T _).ne_zero)
  let n := F.natTrailingDegree
  have hdiv : Polynomial.X ^ n ∣ F := Polynomial.X_pow_dvd_iff.mpr
    (fun _ hn => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hn)
  obtain ⟨P,hP⟩ := hdiv
  refine ⟨P, (s : ℤ) - n, ?_, ?_⟩
  · apply mul_right_cancel₀ (isUnit_T (R := ℤ) (n : ℤ)).ne_zero
    rw [mul_assoc Q, ← T_add, sub_add_cancel, ← hF, hP, map_mul,
      Polynomial.toLaurent_X_pow, mul_comm]
  · have hn : F.coeff n ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr h
    rwa [hP, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hn

/-- Lemma 1 with its explicit degree and quotient ring. -/
theorem lemma1_quotient (Q : R) (hQ : Q ≠ 0) :
    ∃ (P : Polynomial ℤ) (t : ℤ) (D : ℕ), P.toLaurent = Q * T t ∧
      P.coeff 0 ≠ 0 ∧ 1 ≤ D ∧ ∀ (a : ℤ) (m L : ℕ), 0 < m →
      ∃ A : Finset (Cyclic Q), A.card ≤ D^m * (1+L)^P.natDegree ∧
        ∀ z, Line (1 : Cyclic Q) a m L z → z ∈ A := by
  obtain ⟨P,t,hP,h0⟩ := normalize_laurent Q hQ
  have hn : P ≠ 0 := fun he => h0 (by simp [he])
  obtain ⟨D,hD,cov⟩ := normalized_count Q P hn t hP
  exact ⟨P,t,D,hP,h0,hD,cov _ _ (kills_cyclic Q 1)⟩

end LampSpeed.Strip
