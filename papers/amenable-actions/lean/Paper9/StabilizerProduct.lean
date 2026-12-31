import Paper9.StabilizerFirst

/-! Pass from quotient first-factor data to global eventual
agreement, including the possibility of infinitely many distinct
stabilizer subgroups and nontrivial fixed points. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed

variable {P L X : Type} [Group P] [Group L] [TopologicalSpace X] [T2Space X]
  [ZeroDimensionalSpace X] [SecondCountableTopology X] [MulAction (P × L) X]
  [ContinuousConstSMul (P × L) X]

namespace Occurring

theorem cover (h : Rigid P) (H : ↥(Occurring P L X)) (q : Works (Residue H.val) L) :
    Nonempty ((strata P L X h).Cover H) := by
  obtain ⟨U,fu,hu⟩ := q
  let : MulAction (U × L) (↥(fiber h H)) := act h H U
  have : ContinuousConstSMul (U × L) (↥(fiber h H)) := act_cont h H U
  have : ZeroDimensionalSpace (↥(fiber h H)) := zero_subspace _
  have u := hu (↥(fiber h H)) (free h H U)
  obtain ⟨R,ne,rep⟩ := representatives U
  let r (q : Residue H.val) := ((lift H.val q).val,(1 : L))
  refine (strata P L X h).ofQ H u (move H.val U) (fun _ _ => rfl)
    (fun g => (fixes _ _).mpr (lift H.val g.1.val).property) (R.image r) (ne.image _) ?_ ?_
  · intro g hg
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hg
    exact (fixes _ _).mpr (lift H.val q).property
  intro x y ho u' hu'
  obtain ⟨q,_,rfl⟩ := mem_image.mp hu'
  obtain ⟨g,hg⟩ := ho
  have gn : g.1 ∈ Norm H.val := by
    apply (fixes H _).mp
    have e := (strata P L X h).equiv g x.val
    rw [hg,show (strata P L X h).label x.val = H from x.property,
      show (strata P L X h).label y.val = H from y.property] at e
    exact e.symm
  let a : Norm H.val := ⟨g.1,gn⟩
  obtain ⟨t,ht,v,ev⟩ := rep (q * (a : Residue H.val))
  refine ⟨_,mem_image_of_mem r ht,⟨_,mem_fiber h H (r t) (lift _ _).property x⟩,
    ⟨_,mem_fiber h H (r q) (lift _ _).property y⟩,rfl,rfl,(v,g.2),?_⟩
  apply Subtype.ext
  change move H.val U (v,g.2) • r t • x.val = r q • y.val
  rw [← hg,← mul_smul,← mul_smul]
  have e : ((lift H.val v.val * lift H.val t : Norm H.val) : Residue H.val) =
      ((lift H.val q * a : Norm H.val) : Residue H.val) := by
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,lift_eq,lift_eq,lift_eq,ev]
  have eq := equal_act _ (label h H x.property) e g.2
  rw [show r q * g = ((lift H.val q).val * g.1,g.2) by ext <;> simp [r]]
  simp only [move,r,Prod.mk_mul_mk,mul_one]
  exact eq

end Occurring

theorem product_agreement (h : Rigid P)
    (cs : (Set.range (firstStabilizer P L (X := X))).Countable)
    (w : ∀ H : Subgroup P, Works (Residue H) L) : Agreement (P × L) X := by
  have : Countable (↥(Occurring P L X)) := (cs.insert ⊥).to_subtype
  exact (Occurring.strata P L X h).agreement fun H => Occurring.cover h H (w H.val)

end Paper9.Embed
