import LampSpeed.StripCost
import LampSpeed.StripTorsion

/-! §2, Lemma 2. Combine the free-coordinate count, the torsion
count and the possible final heights in the prescribed interval. -/

open Finset
namespace LampSpeed.Strip

variable {N : Type} [AddCommGroup N] [Module R N] {r b : ℕ}

private theorem torsion_cover (gen : Fin r → N) (U : Submodule R N)
    {Q : R} (hQ : Q ≠ 0) (hq : ∀ j, Q • gen j ∈ U) :
    ∃ D q : ℕ, 1 ≤ D ∧ ∀ (a : ℤ) (m L : ℕ), 0 < m →
      ∃ B : Finset (N ⧸ U), B.card ≤ D^m * (1+L)^q ∧
        ∀ z, Written gen a m L z → U.mkQ z ∈ B := by
  obtain ⟨D, q, hD, hc⟩ := lemma1 Q hQ
  let g (j : Fin r) := U.mkQ (gen j)
  have hz (j : Fin r) : Q • g j = 0 := by
    rw [show g j = U.mkQ (gen j) from rfl, ← map_smul, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (hq j)
  refine ⟨D^r, q*r, Nat.one_le_pow _ D hD, ?_⟩
  intro a m L hm
  obtain ⟨B,hB,cover⟩ := combine_lines g a m L _ fun j => hc _ _ (hz j) _ _ _ hm
  refine ⟨B, ?_, fun z hw => cover _ (hw.project U)⟩
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m r] at hB
  rw [← pow_mul]
  exact hB

/-- Lemma 2, formula (2). The constants are natural numbers so the
ceilings at c and cL do not change these bounds. We count a superset:
all written lamp vectors paired with any terminal site of the interval. -/
theorem lemma2 [Module.Finite R N] (gen : Fin r → N) (hrank : rank N = b) :
    ∃ c D q : ℕ, 1 ≤ c ∧ 1 ≤ D ∧ ∀ (a : ℤ) (m L : ℕ), 0 < m →
      ∃ F : Finset (N × ℤ),
        F.card ≤ m * (2^(m+2*c) * Nat.choose (c*L + (m+2*c)) (m+2*c))^b *
          D^m * (1+L)^q ∧
        ∀ z h, a ≤ h → h < a+m → Written gen a m L z → (z,h) ∈ F := by
  classical
  obtain ⟨e,Q,he,hQ,hgen⟩ := denominators gen hrank
  obtain ⟨c,hc,free⟩ := free_cost gen e Q hgen
  obtain ⟨D,q,hD,tors⟩ := torsion_cover gen (freeSpan e) hQ hgen
  refine ⟨c,D,q,hc,hD,?_⟩
  intro a m L hm
  obtain ⟨A,hA,ca⟩ := free_cover e (a-c) (m+2*c) (c*L)
  obtain ⟨B,hB,cb⟩ := tors a m L hm
  let project (z : N) := (Q • z, (freeSpan e).mkQ z)
  let recover := Function.invFun project
  have left : Function.LeftInverse recover project :=
    Function.leftInverse_invFun (detect_injective he hQ)
  let I := Ico a (a+m)
  have hI : I.card = m := by unfold I; rw [Int.card_Ico]; omega
  refine ⟨((A ×ˢ B).image recover) ×ˢ I, ?_, ?_⟩
  · rw [card_product, hI, Nat.mul_comm _ m]
    have hAB := Nat.mul_le_mul hA hB
    rw [← card_product] at hAB
    exact (Nat.mul_le_mul_left _ (card_image_le.trans hAB)).trans_eq (by ac_rfl)
  · intro z h hl hu hw
    exact mem_product.mpr ⟨mem_image.mpr ⟨project z, mem_product.mpr
      ⟨ca _ (free _ _ _ _ hw), cb _ hw⟩, left z⟩, mem_Ico.mpr ⟨hl,hu⟩⟩

end LampSpeed.Strip
