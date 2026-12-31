import Paper9.StabilizerLabels

/-! §8.3. On each stratum the normalizer quotient acts freely
in the first coordinate. Work directly with a finite-index subgroup
of this quotient and an arbitrary second factor. -/

open Filter Topology TopologicalSpace
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed

def FreeFirst (B L X : Type) [Group B] [Group L] [MulAction (B × L) X] :=
  ∀ b : B, ∀ x : X, (b,(1:L)) • x = x → b = 1

def Works (B L : Type) [Group B] [Group L] : Prop :=
  ∃ U : Subgroup B, U.FiniteIndex ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
      [SecondCountableTopology Y] [MulAction (U × L) Y] [ContinuousConstSMul (U × L) Y],
      FreeFirst U L Y → PropertyQ (U × L) Y

variable {P L X : Type} [Group P] [Group L]

abbrev Norm (H : Subgroup P) := Subgroup.normalizer (H : Set P)
abbrev Residue (H : Subgroup P) := ↥(Norm H) ⧸ H.subgroupOf (Norm H)

namespace Occurring
variable [MulAction (P × L) X]

def lift (H : Subgroup P) (q : Residue H) : Norm H := q.out

theorem lift_eq (H : Subgroup P) (q : Residue H) : (lift H q : Residue H) = q :=
  QuotientGroup.out_eq' _

theorem equal_act (H : Subgroup P) {x : X} (hx : firstStabilizer P L x = H)
    {a b : Norm H} (e : (a : Residue H) = (b : Residue H)) (l : L) :
    (a.val,l) • x = (b.val,l) • x := by
  have k : a⁻¹*b ∈ H.subgroupOf (Norm H) := QuotientGroup.eq.mp e
  have he : a.val⁻¹ * b.val ∈ firstStabilizer P L x := hx.ge (show a.val⁻¹ * b.val ∈ H from k)
  rw [mem_stab] at he
  apply (MulAction.injective (a.val,l)⁻¹)
  dsimp only
  rw [inv_smul_smul,← mul_smul]
  have m : (a.val,l)⁻¹ * (b.val,l) = (a.val⁻¹ * b.val,1) := by ext <;> simp
  rw [m,he]

def move (H : Subgroup P) (U : Subgroup (Residue H)) (g : U × L) : P × L :=
  ((lift H g.1.val).val,g.2)

variable [TopologicalSpace X] [T2Space X] [ContinuousConstSMul (P × L) X]
  (h : Rigid P) (H : ↥(Occurring P L X)) (U : Subgroup (Residue H.val))

abbrev fiber := (strata P L X h).stratum H

theorem label {x : X} (hx : x ∈ fiber h H) : firstStabilizer P L x = H.val :=
  congrArg Subtype.val hx

theorem mem_fiber (g : P × L) (hg : g.1 ∈ Norm H.val) (x : ↥(fiber h H)) :
    g • x.val ∈ fiber h H := by
  change (strata P L X h).label (g • x.val) = H
  rw [(strata P L X h).equiv,show (strata P L X h).label x.val = H from x.property]
  exact (fixes H g).mpr hg

abbrev act : MulAction (U × L) (↥(fiber h H)) where
  smul g x := ⟨move H.val U g • x.val,mem_fiber h H _ (lift _ _).property x⟩
  one_smul x := by
    apply Subtype.ext
    have e : (lift H.val (1 : Residue H.val) : Residue H.val) = ((1 : Norm H.val) : Residue H.val) :=
      lift_eq ..
    exact (equal_act _ (label h H x.property) e (1 : L)).trans (one_smul (P × L) x.val)
  mul_smul g t x := by
    apply Subtype.ext
    have e : (lift H.val (g.1.val*t.1.val) : Residue H.val) =
        ((lift H.val g.1.val * lift H.val t.1.val : Norm H.val) : Residue H.val) := by
      rw [QuotientGroup.mk_mul,lift_eq,lift_eq,lift_eq]
    exact (equal_act _ (label h H x.property) e (g.2*t.2)).trans
      (mul_smul (move H.val U g) (move H.val U t) x.val)

theorem act_cont :
    let := act h H U
    ContinuousConstSMul (U × L) (↥(fiber h H)) :=
  let := act h H U
  ⟨fun g => ((continuous_const_smul (move H.val U g)).comp continuous_subtypeVal).subtype_mk _⟩

theorem free :
    let := act h H U
    FreeFirst U L (↥(fiber h H)) := by
  intro _act b x e
  have a : (lift H.val b.val).val ∈ firstStabilizer P L x.val :=
    congrArg Subtype.val e
  rw [label h H x.property] at a
  apply Subtype.ext
  change b.val = 1
  rw [← lift_eq H.val b.val]
  exact (QuotientGroup.eq_one_iff _).mpr a

end Occurring
end Paper9.Embed
