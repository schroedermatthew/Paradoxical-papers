import Paper9.EmbedAbelian
import Paper9.EmbedTF

/-! §8.4. Theorem F. Parts (b) and (c) use an actual finite-index
subgroup and a chosen isomorphism from the product. The clopen
component estimate CJMST is proved in DimFinish. -/

open TopologicalSpace
open scoped Classical
namespace Paper9
open Embed

variable {G P A L X : Type} [Group G] [Group P] [CommGroup A] [Group L]

theorem Polycyclic.countable (h : Polycyclic G) : Countable G := by
  induction h with
  | trivial => infer_instance
  | @step G _ H n c h ih =>
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp c
    have : Countable (G ⧸ H) := by
      apply Function.Surjective.countable (f := fun z : ℤ => g ^ z)
      intro q
      exact Subgroup.mem_zpowers_iff.mp (show q ∈ Subgroup.zpowers g by rw [hg]; trivial)
    exact Countable.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm

theorem VirtuallyPolycyclic.countable_group (h : VirtuallyPolycyclic G) : Countable G := by
  obtain ⟨H,i,p⟩ := h
  have := p.countable
  exact Countable.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm

theorem countable_of_product [Countable P] [Countable L] (H : Subgroup G) [H.FiniteIndex]
    (e : (P × L) ≃* H) : Countable G := by
  have : Countable H := Countable.of_equiv _ e.toEquiv
  exact Countable.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm

variable [TopologicalSpace X] [T2Space X] [ZeroDimensionalSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X] [Countable L]

theorem theoremFb (dim : CJMST) (H : Subgroup G) [H.FiniteIndex] (e : (P × L) ≃* H)
    (p : VirtuallyPolycyclic P) (lf : LocallyFiniteGroup L) :
    EmbedsE0 (Orbit G (X := X)) := by
  have := p.countable_group
  have := countable_of_product H e
  let : MulAction (P × L) X := MulAction.compHom X e.toMonoidHom
  have : ContinuousConstSMul (P × L) X := ⟨fun g => continuous_const_smul (e g).val⟩
  exact lemma21 (Agreement.finiteIndex H (digits X)
    (Agreement.compHom e.toMonoidHom e.surjective (poly_agreement dim p lf)))

theorem theoremFc (dim : CJMST) [Countable A] (H : Subgroup G) [H.FiniteIndex]
    (e : (A × L) ≃* H) (lf : LocallyFiniteGroup L)
    (cs : (Set.range (fun x : X => (MulAction.stabilizer G x).comap
      ((H.subtype.comp e.toMonoidHom).comp (MonoidHom.inl A L)))).Countable) :
    EmbedsE0 (Orbit G (X := X)) := by
  have := countable_of_product H e
  let : MulAction (A × L) X := MulAction.compHom X e.toMonoidHom
  have : ContinuousConstSMul (A × L) X := ⟨fun g => continuous_const_smul (e g).val⟩
  have a : (Set.range (firstStabilizer A L (X := X))).Countable := cs
  exact lemma21 (Agreement.finiteIndex H (digits X)
    (Agreement.compHom e.toMonoidHom e.surjective (comm_agreement dim lf a)))

end Paper9
