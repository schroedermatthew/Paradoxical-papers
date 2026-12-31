import LampSpeed.StripDefs
import Mathlib.LinearAlgebra.Dimension.Localization

/-! §2, Lemma 2. Choose a maximal independent family. A single nonzero
Laurent polynomial sends every given generator into its free span. -/

open Finset
open scoped TensorProduct
namespace LampSpeed.Strip

variable {N : Type} [AddCommGroup N] [Module R N] {r b : ℕ}

/-- The rank used here agrees with dimension after extension of scalars to
the fraction field of integral Laurent polynomials. -/
theorem rank_fraction (N : Type) [AddCommGroup N] [Module R N] :
    rank N = Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) := by
  let f := TensorProduct.mk R (FractionRing R) N 1
  have bc : IsBaseChange (FractionRing R) f :=
    IsBaseChange.of_equiv (LinearEquiv.refl (FractionRing R) _) (fun _ => rfl)
  exact bc.finrank_eq.symm

noncomputable abbrev freeSpan (e : Fin b → N) : Submodule R N := Submodule.span R (Set.range e)

/-- Multiplication by a nonzero polynomial is injective on the free span.
Pairing that multiple with the quotient records the original point exactly. -/
theorem detect_injective {e : Fin b → N} (he : LinearIndependent R e)
    {Q : R} (hq : Q ≠ 0) :
    Function.Injective (fun z => (Q • z, (freeSpan e).mkQ z)) := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hxy := (Submodule.Quotient.eq (freeSpan e)).mp h₂
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hxy
  have hzero : (∑ i, (Q * f i) • e i) = 0 := by
    simp only [mul_smul, ← smul_sum, hf, smul_sub, h₁, sub_self]
  have hf0 (i : Fin b) : f i = 0 :=
    (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp he) _ hzero i)).resolve_left hq
  exact sub_eq_zero.mp (hf.symm.trans (by simp [hf0]))

variable [Module.Finite R N]

private theorem one_denominator {e : Fin b → N} (he : LinearIndependent R e)
    (h : rank N = b) (x : N) : ∃ t : R, t ≠ 0 ∧ t • x ∈ freeSpan e := by
  let e' : Option (Fin b) → N := fun i => Option.elim i x e
  have hn : ¬ LinearIndependent R e' := by
    intro hi
    have hb := hi.fintype_card_le_finrank
    rw [Fintype.card_option, Fintype.card_fin, ← rank, h] at hb
    omega
  obtain ⟨f, hf, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  rw [Fintype.sum_option] at hf
  change f none • x + (∑ i, f (some i) • e i) = 0 at hf
  refine ⟨f none, ?_, ?_⟩
  · intro hz
    rw [hz, zero_smul, zero_add] at hf
    cases j with
    | none => exact hj hz
    | some i => exact hj ((Fintype.linearIndependent_iff.mp he) _ hf i)
  · apply (Submodule.mem_span_range_iff_exists_fun R).mpr
    exact ⟨fun i => -f (some i), by
      simp only [neg_smul, sum_neg_distrib]
      exact (eq_neg_of_add_eq_zero_left hf).symm⟩

/-- The generated submodule has a common denominator, with no assumption
of torsion freeness on the ambient module. -/
theorem denominators (gen : Fin r → N) (h : rank N = b) :
    ∃ (e : Fin b → N) (Q : R), LinearIndependent R e ∧ Q ≠ 0 ∧
      ∀ j, Q • gen j ∈ freeSpan e := by
  obtain ⟨e, he⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := N) h.ge
  choose t ht hgen using fun j => one_denominator he h (gen j)
  refine ⟨e, ∏ j, t j, he, prod_ne_zero_iff.mpr (fun j _ => ht j), ?_⟩
  intro j
  obtain ⟨p,hp⟩ := dvd_prod_of_mem t (mem_univ j)
  rw [hp, mul_comm, mul_smul]
  exact (freeSpan e).smul_mem p (hgen j)

end LampSpeed.Strip
