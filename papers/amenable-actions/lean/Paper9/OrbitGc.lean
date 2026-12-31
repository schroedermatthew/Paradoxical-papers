import Paper9.OrbitGCentre
import Paper9.StabilizerGc
import Paper9.StabilizerGcCore

/-! Theorem G(c) with only the external clopen dimension input.
Take the faithful image on one component before applying the reduced theorem. -/

open Set
noncomputable section
namespace Paper9
open OrbitG Embed

variable {G X : Type} [Group G] [Countable G] [MetricSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [CompactSpace X] [Nonempty X] [PerfectSpace X]
  [TotallyDisconnectedSpace X]

theorem theoremGc (dim : CJMST) (W : Subgroup G) [W.FiniteIndex]
    (lf : LocallyFiniteGroup (W ⧸ Subgroup.center W)) (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  let x := Classical.arbitrary X
  let J := returns W.normalCore x
  let V := piece W.normalCore x
  have c : Component J V := piece_component _ hm x
  have le : W.normalCore ≤ J := by
    intro g hg
    exact subset_closure (show g • x ∈ MulAction.orbit W.normalCore x from ⟨⟨g,hg⟩,rfl⟩)
  let := c.action
  have : ContinuousConstSMul J V := c.continuous
  have : Nonempty V := c.ne.to_subtype
  have : CompactSpace V := isCompact_iff_compactSpace.mp c.cl.1.isCompact
  have := c.perfect
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  apply c.lift hm
  let f := MulAction.toPermHom J V
  let Q := f.range
  let π : J →* Q := f.rangeRestrict
  have sur : Function.Surjective π := f.rangeRestrict_surjective
  have : Countable Q := sur.countable
  let : MulAction Q V := MulAction.compHom V Q.subtype
  have : ContinuousConstSMul Q V := ⟨by
    intro q
    obtain ⟨g,rfl⟩ := sur q
    exact continuous_const_smul g⟩
  have mQ : MulAction.IsMinimal Q V := ⟨fun y => ((c.minimal hm).dense_orbit y).mono (by
    rintro _ ⟨g,rfl⟩
    exact ⟨π g,rfl⟩)⟩
  have eq : Orbit J (X := V) = Orbit Q (X := V) := by
    ext y z
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨π g,rfl⟩
    rintro ⟨q,rfl⟩
    obtain ⟨g,rfl⟩ := sur q
    exact ⟨g,rfl⟩
  change SingleHomeomorphism (Orbit J (X := V))
  rw [eq]
  obtain ⟨U,P,i,n,sub,comm,loc,rep⟩ := core_center W lf J le π sur
  apply reduced_gc dim mQ U P sub comm loc
  intro p hp y fix
  obtain ⟨g,rfl,com⟩ := rep _ hp
  apply Subtype.ext
  apply Equiv.ext
  intro z
  exact Subtype.ext (component_kernel W.normalCore hm x g.val com y.val y.property
    (congrArg Subtype.val fix) z.val z.property)

end Paper9
