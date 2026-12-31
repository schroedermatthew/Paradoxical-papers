import Paper9.EmbedRigid
import Paper9.StabilizerExhaust

/-! §8. Theorem F(a), with the precise external cover theorem
as an explicit argument. -/

open TopologicalSpace
open scoped Classical
namespace Paper9

/-- Theorem 22, the cited free-action input of CJMST23. -/
def CJMST : Prop := ∀ (Q : Type) [Group Q], VirtuallyPolycyclic Q → Embed.FreeDimension Q

namespace Embed

theorem works_unit (dim : CJMST) {B : Type} [Group B] [Countable B]
    (p : LocallyVirtuallyPolycyclic B) : Works B Unit := by
  have lf : LocallyFiniteGroup Unit := fun _ => Set.toFinite _
  apply works lf ⊤
  intro K fg
  have a := (p.subgroup _ (⊤ : Subgroup B).subtype_injective) K fg
  exact ⟨⊥,inferInstance,inferInstance,Or.inl inferInstance,
    dim _ (a.image _ (QuotientGroup.mk'_surjective _))⟩

theorem Agreement.compHom {G W X : Type} [Group G] [Group W] [TopologicalSpace X]
    [MulAction G X] (f : W →* G) (sur : Function.Surjective f)
    (h : let := MulAction.compHom X f; Agreement W X) : Agreement G X := by
  let := MulAction.compHom X f
  obtain ⟨s,c,b,m⟩ := h
  refine ⟨s,c,?_,?_⟩
  · intro n
    obtain ⟨D,hd⟩ := b n
    refine ⟨D.image f,fun x => ?_⟩
    obtain ⟨g,hg,e⟩ := hd x
    exact ⟨_,Finset.mem_image_of_mem _ hg,e⟩
  rintro x y ⟨g,hg⟩
  obtain ⟨w,rfl⟩ := sur g
  exact m _ _ ⟨w,hg⟩

end Embed

open Embed

variable {G X : Type} [Group G] [Countable G] [TopologicalSpace X] [T2Space X]
  [ZeroDimensionalSpace X] [SecondCountableTopology X]
  [MulAction G X] [ContinuousConstSMul G X]

theorem theoremFa_agreement (dim : CJMST) (p : LocallyVirtuallyPolycyclic G)
    (cs : (Set.range (MulAction.stabilizer G (α := X))).Countable) : Agreement G X := by
  let f := MonoidHom.fst G Unit
  let : MulAction (G × Unit) X := MulAction.compHom X f
  have : ContinuousConstSMul (G × Unit) X := ⟨fun g => continuous_const_smul g.1⟩
  have a : (Set.range (firstStabilizer G Unit (X := X))).Countable := by
    have e : firstStabilizer G Unit (X := X) = MulAction.stabilizer G := by
      funext x
      ext g
      rfl
    rwa [e]
  exact Agreement.compHom f (fun g => ⟨(g,1),rfl⟩)
    (product_agreement p.rigid a fun H => works_unit dim (p.residue H))

theorem theoremFa (dim : CJMST) (p : LocallyVirtuallyPolycyclic G)
    (cs : (Set.range (MulAction.stabilizer G (α := X))).Countable) :
    EmbedsE0 (Orbit G (X := X)) :=
  lemma21 (theoremFa_agreement dim p cs)

end Paper9
