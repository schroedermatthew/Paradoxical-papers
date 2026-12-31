import Paper8.EffectiveKernel
import Paper8.TowerPieces
import Paper8.Labels

/-! Section 4.2. The effective action still has the same orbits and
the same moves on X. Lift a labeled cover back along the image map. -/

noncomputable section
namespace Paper8

namespace Effective

variable {G H Q X : Type} [Group G] [Group H] [Group Q] [TopologicalSpace X]
  [MulAction G X] [MulAction H X] {π : G →* Q} {ρ : H →* Q}

/-- Every piece keeps its domain, image and label. -/
theorem lift_cover (f : G →* H) (hf : Function.Surjective f)
    (hq : ∀ g, ρ (f g) = π g) (ha : ∀ (g : G) (x : X), f g • x = g • x)
    {E : Finset Q} {P O : Set X} (c : HasLabeledCover ρ E P O) :
    HasLabeledCover π E P O := by
  obtain ⟨c⟩ := c
  choose d hd using fun i => hf (c.d i)
  have label (i) : π (d i) = ρ (c.d i) := by rw [← hq,hd]
  have act (i) (x : X) : d i • x = c.d i • x := by rw [← ha,hd]
  refine ⟨⟨c.I,c.finite,c.U,d,c.opened,c.covers,?_,?_,?_⟩⟩
  · intro i x hx
    rw [act]
    exact c.inside i x hx
  · intro i
    rw [label]
    exact c.label i
  · intro i j x y hx hy he ha
    rw [label,label] at he
    rw [act,act] at ha
    exact c.separates i j x y hx hy he ha

end Effective

open Effective in
/-- A locally finite effective kernel suffices for the original action.
No polynomial growth or exponent assumption is needed. -/
theorem effective_cover {G Q X : Type} [Group G] [Group Q]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (π : G →* Q) (hs : Function.Surjective π) (hk : LocalKernel (projection π X))
    {O : Set X} (hm : MulAction.IsMinimal G X)
    (local_cover : ∀ {H : Type} [Group H] [MulAction H X] [ContinuousConstSMul H X]
      (ρ : H →* Q), Function.Surjective ρ → LocalKernel ρ → MulAction.IsMinimal H X →
      ∃ E : Finset Q, HasLabeledCover ρ E Set.univ O) :
    ∃ E : Finset Q, HasLabeledCover π E Set.univ O := by
  let actionMap : Image π X →* Equiv.Perm X :=
    (MonoidHom.snd _ _).comp (Image π X).subtype
  let : MulAction (Image π X) X := MulAction.compHom X actionMap
  have act (g : G) (x : X) : push π X g • x = g • x := rfl
  let : ContinuousConstSMul (Image π X) X := by
    constructor
    intro u
    obtain ⟨g,rfl⟩ := onto π X u
    exact continuous_const_smul g
  have minimal : MulAction.IsMinimal (Image π X) X := by
    apply (minimal_iff_hits _ _).mpr
    intro x V hV hn
    obtain ⟨g,hg⟩ := (minimal_iff_hits G X).mp hm x V hV hn
    exact ⟨push π X g,hg⟩
  obtain ⟨E,c⟩ := local_cover (projection π X) (projection_onto π X hs)
    hk minimal
  exact ⟨E,lift_cover _ (onto π X) (commute π) act c⟩

end Paper8
