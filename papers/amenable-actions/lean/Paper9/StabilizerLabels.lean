import Paper9.StabilizerOfQ
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! §8.3. The labels are the first-factor stabilizers and the
trivial subgroup, with the action by conjugation. -/

open Filter Topology TopologicalSpace
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed

def Rigid (P : Type) [Group P] : Prop :=
  ∀ (g : P) (H : Subgroup P), ¬ H < MulAut.conj g • H

def firstStabilizer (P L : Type) [Group P] [Group L] {X : Type} [MulAction (P × L) X]
    (x : X) : Subgroup P :=
  (MulAction.stabilizer (P × L) x).comap (MonoidHom.inl P L)

def Occurring (P L X : Type) [Group P] [Group L] [MulAction (P × L) X] : Set (Subgroup P) :=
  insert ⊥ (Set.range (firstStabilizer P L (X := X)))

namespace Occurring
variable {P L X : Type} [Group P] [Group L] [MulAction (P × L) X]

theorem mem_stab (p : P) (x : X) :
    p ∈ firstStabilizer P L x ↔ (p, (1 : L)) • x = x := Iff.rfl

theorem equiv (g : P × L) (x : X) :
    firstStabilizer P L (g • x) = MulAut.conj g.1 • firstStabilizer P L x := by
  ext p
  change (p,(1:L)) • (g • x) = g • x ↔
    p ∈ (firstStabilizer P L x).map (MulAut.conj g.1).toMonoidHom
  rw [Subgroup.mem_map_equiv,MulAut.conj_symm_apply,mem_stab]
  have e : (g.1⁻¹ * p * g.1,(1:L)) = g⁻¹ * (p,1) * g := by
    ext <;> simp
  rw [e,mul_smul,mul_smul,inv_smul_eq_iff]

theorem stable (g : P × L) (H : ↥(Occurring P L X)) :
    MulAut.conj g.1 • H.val ∈ Occurring P L X := by
  obtain ⟨H,h⟩ := H
  rcases h with h|⟨x,rfl⟩
  · subst H
    exact Set.mem_insert_iff.mpr (Or.inl (Subgroup.map_bot _))
  exact Set.mem_insert_iff.mpr (Or.inr ⟨g • x,equiv g x⟩)

instance action : MulAction (P × L) (↥(Occurring P L X)) where
  smul g H := ⟨_,stable g H⟩
  one_smul H := Subtype.ext (show MulAut.conj (1 : P) • H.val = H.val by rw [map_one,one_smul])
  mul_smul g h H := Subtype.ext (show MulAut.conj (g.1*h.1) • H.val =
    MulAut.conj g.1 • MulAut.conj h.1 • H.val by rw [map_mul,mul_smul])

theorem fixes (H : ↥(Occurring P L X)) (g : P × L) :
    g • H = H ↔ g.1 ∈ Subgroup.normalizer H.val :=
  Subtype.ext_iff.trans Subgroup.mem_normalizer_iff_map_conj_eq.symm

variable [TopologicalSpace X] [T2Space X] [ContinuousConstSMul (P × L) X]

def strata (P L X : Type) [Group P] [Group L] [TopologicalSpace X] [T2Space X]
    [MulAction (P × L) X] [ContinuousConstSMul (P × L) X] (h : Rigid P) :
    Strata (P × L) X (↥(Occurring P L X)) where
  label x := ⟨firstStabilizer P L x,Set.mem_insert_of_mem _ (Set.mem_range_self x)⟩
  equiv g x := Subtype.ext (equiv g x)
  closed H := by
    have e : {x : X | H.val ≤ firstStabilizer P L x} =
        ⋂ p : H.val, {x : X | (p.val,(1:L)) • x = x} := by
      ext x
      simp only [Set.mem_iInter,Set.mem_ofPred_eq]
      exact ⟨fun a p => a p.property,fun a p hp => a ⟨p,hp⟩⟩
    change IsClosed {x : X | H.val ≤ firstStabilizer P L x}
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq (continuous_const_smul _) continuous_id
  root := ⟨⊥,Set.mem_insert ..⟩
  bottom _ := bot_le (α := Subgroup P)
  fixed g := Subtype.ext (Subgroup.map_bot _)
  strict := by
    intro g H K e
    exact lt_of_le_not_ge (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr e.le)
      fun a => e.not_ge (Subgroup.pointwise_smul_le_pointwise_smul_iff.mp a)
  anti g H := h g.1 H.val

end Occurring
end Paper9.Embed
