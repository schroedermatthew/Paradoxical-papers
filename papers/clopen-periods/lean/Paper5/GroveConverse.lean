import Paper5.GroveLayers

/-! # The converse following Lemma 7 (§5.3)

Every equivariant integral weight constant on components produces a
relation. Multiply each edge bit by the weight at its initial vertex.
-/
namespace Paper5.Grove.Family
open Classical Finset
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [Fintype L] (F : Family Γ X L)
local notation "W" => V Γ L

/-- The weighted rank is zero in coinvariants on the space of ends.
Values on inactive vertices do not affect this equation. -/
theorem lemma7_converse (w : W → C(X,ℤ))
    (eqv : ∀ g : Γ, ∀ x v, w (g • v) (g • x) = w v x)
    (same : ∀ x v u, F.Linked x v u → w u x = w v x) :
    ((∑ l, w (V.mk 1 l) * F.rank (V.mk 1 l)).comp F.stopProj).comp F.includeWhole ∈
      differences Γ F.Whole := by
  let A (v u : W) := ((w v).comp F.stopProj * F.bit (v,u)).comp F.includeWhole
  have shift (g : Γ) (v u : W) (z : F.Whole) : A (g • v) (g • u) (g • z) = A v u z := by
    change w (g • v) (g • z.val.val.1) * F.bit (g • v,g • u) (g • z.val) =
      w v z.val.val.1 * F.bit (v,u) z.val
    rw [eqv]
    exact congrArg _ (F.bit_smul g z.val (v,u))
  let a : L × W → C(F.Whole,ℤ) := fun e => A ⟨1,e.1⟩ e.2
  let b : L × W → C(F.Whole,ℤ) := fun e => pull e.2.pos (a e)
  have rev (e : L × W) : b (reverseArc e) = A e.2 ⟨1,e.1⟩ := by
    ext z
    have h := shift e.2.pos⁻¹ e.2 ⟨1,e.1⟩ z
    change A ⟨e.2.pos⁻¹ * e.2.pos,e.2.layer⟩ ⟨e.2.pos⁻¹ * 1,e.1⟩ (e.2.pos⁻¹ • z) = _ at h
    rw [inv_mul_cancel,mul_one] at h
    exact h
  have h : ((∑ l, w (V.mk 1 l) * F.rank (V.mk 1 l)).comp F.stopProj).comp F.includeWhole =
      ∑ e ∈ (univ : Finset L) ×ˢ F.sites, (a e - b (reverseArc e)) := by
    ext z
    rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,sum_apply,sum_product,sum_apply]
    apply sum_congr rfl
    intro l _
    rw [mul_apply,sum_apply]
    have term (u : W) : (a (l,u) - b (reverseArc (l,u))) z =
        w ⟨1,l⟩ z.val.val.1 * (F.bit (⟨1,l⟩,u) z.val - F.bit (u,⟨1,l⟩) z.val) := by
      rw [rev,sub_apply,mul_sub]
      change _ - w u z.val.val.1 * F.bit (u,⟨1,l⟩) z.val = _
      by_cases e : F.edge z.val.val.1 u ⟨1,l⟩
      · rw [same _ ⟨1,l⟩ u (.edge .self (.inr e))]
        rfl
      rw [F.bit_apply]
      simp only [e,false_and,↓reduceIte,mul_zero]
      rfl
    simp_rw [term,←mul_sum]
    simp only [F.balance z.val _ _ (F.nbr_sites l),z.property,↓reduceIte,add_zero]
    rfl
  have hb : ∑ e ∈ (univ : Finset L) ×ˢ F.sites, b (reverseArc e) =
      ∑ e ∈ (univ : Finset L) ×ˢ F.sites, b e := by
    have hi : Function.Injective (reverseArc (Γ:=Γ) (L:=L)) :=
      (show Function.LeftInverse reverseArc reverseArc from reverse_twice).injective
    rw [←sum_image hi.injOn,F.reverse_set]
  rw [h,sum_sub_distrib,hb,←sum_sub_distrib]
  exact AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _

end Paper5.Grove.Family
