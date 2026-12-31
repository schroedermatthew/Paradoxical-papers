import Paper7.StoneClaims
import Paper7.StoneCompare

/-! # Paper 7, §2.3. Testing comparison on finite groups

Counting on a single orbit suffices even when the chosen clopen set
meets only part of that orbit. This is a check of the comparison
hypothesis. It does not cover infinite groups.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Stone

/-- The comparison holds for a finite group, including the empty subset. -/
theorem comparison_finite (G : Type) [Group G] [Finite G] : Comparison G := by
  intro X _ _ _ _ _ _ _ _ B _ i j hj p
  rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · refine ⟨fun _ => (1,⟨0,hj⟩),(IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Filter.Eventually.of_forall fun _ => rfl),?_,?_⟩ <;> simp
  obtain ⟨l,_,maps,inj⟩ := p
  let R := range (fun g : G => g • x) ∩ B
  have fr : R.Finite := (finite_range (fun g : G => g • x)).inter_of_left _
  let S := fr.toFinset
  have pos : 0 < S.card := Finset.card_pos.mpr
    ⟨x,fr.mem_toFinset.mpr ⟨⟨1,one_smul _ _⟩,hx⟩⟩
  have bound : (S ×ˢ (Finset.univ : Finset (Fin (3*i)))).card ≤
      (S ×ˢ (Finset.univ : Finset (Fin (2*j)))).card := by
    apply Finset.card_le_card_of_injOn (dispatch l)
    · intro a ha
      obtain ⟨⟨g,hg⟩,hb⟩ := fr.mem_toFinset.mp (Finset.mem_product.mp ha).1
      refine Finset.mem_product.mpr ⟨fr.mem_toFinset.mpr ⟨?_,(maps ⟨hb,trivial⟩).1⟩,
        Finset.mem_univ _⟩
      exact ⟨(l a).1*g,by simp only [mul_smul,hg,dispatch]⟩
    · intro a ha b hb eq
      exact inj ⟨(fr.mem_toFinset.mp (Finset.mem_product.mp ha).1).2,trivial⟩
        ⟨(fr.mem_toFinset.mp (Finset.mem_product.mp hb).1).2,trivial⟩ eq
  rw [Finset.card_product,Finset.card_product,Finset.card_univ,Finset.card_univ,
    Fintype.card_fin,Fintype.card_fin] at bound
  have := Nat.le_of_mul_le_mul_left bound pos
  exact Pack.inclusion (by omega)

end Paper7.Stone
