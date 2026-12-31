import Mathlib.Topology.Metrizable.Urysohn
import Paper5.Basic

/-! # The coinduced action in Lemma 3(b) -/

noncomputable section
namespace Paper5

variable {Γ : Type*} [Group Γ]

/-- Equivariant functions on right translates, with the topology of pointwise convergence. -/
def Coind (Δ : Subgroup Γ) (X : Type*) [MulAction Δ X] :=
  {f : Γ → X // ∀ γ : Γ, ∀ δ : Δ, f (γ * (δ : Γ)) = δ⁻¹ • f γ}

namespace Coind
variable {Δ : Subgroup Γ} {X : Type*} [MulAction Δ X]

instance : MulAction Γ (Coind Δ X) where
  smul g f := ⟨fun a => f.val (g⁻¹ * a), fun a d => by
    dsimp only
    rw [← mul_assoc, f.property]⟩
  one_smul f := Subtype.ext (funext fun a => congrArg f.val (show (1 : Γ)⁻¹ * a = a by simp))
  mul_smul g h f := Subtype.ext (funext fun a => congrArg f.val
    (show (g*h)⁻¹ * a = h⁻¹ * (g⁻¹ * a) by simp [mul_assoc]))

def eval (f : Coind Δ X) := f.val 1

theorem eval_smul (δ : Δ) (f : Coind Δ X) : eval ((δ : Γ) • f) = δ • eval f := by
  change f.val ((δ : Γ)⁻¹ * 1) = δ • f.val 1
  simpa using f.property 1 δ⁻¹

variable [TopologicalSpace X]

instance : TopologicalSpace (Coind Δ X) := instTopologicalSpaceSubtype

instance : ContinuousConstSMul Γ (Coind Δ X) := by
  constructor
  intro g
  exact (continuous_pi fun t => (continuous_apply (g⁻¹ * t)).comp
    (continuous_subtypeVal (p := fun f : Γ → X => ∀ γ : Γ, ∀ δ : Δ, f (γ * (δ : Γ)) = δ⁻¹ • f γ))).subtype_mk _

theorem continuous_eval : Continuous (eval : Coind Δ X → X) :=
  (continuous_apply (1 : Γ)).comp continuous_subtypeVal

def tail (Δ : Subgroup Γ) (a : Γ) : Δ :=
  ⟨((Quotient.out (a : Γ ⧸ Δ)) : Γ)⁻¹ * a, QuotientGroup.eq.mp (Quotient.out_eq' _)⟩

theorem tail_mul (a : Γ) (δ : Δ) : tail Δ (a * ↑δ) = tail Δ a * δ := by
  apply Subtype.ext
  simp only [tail, Subgroup.coe_mul, QuotientGroup.mk_mul_of_mem _ δ.property, mul_assoc]

variable [ContinuousConstSMul Δ X]

/-- Coordinates at fixed representatives of the left cosets determine the entire function. -/
def coords (Δ : Subgroup Γ) (X : Type*) [TopologicalSpace X] [MulAction Δ X]
    [ContinuousConstSMul Δ X] : Coind Δ X ≃ₜ (Γ ⧸ Δ → X) where
  toFun f i := f.val i.out
  invFun z := ⟨fun a => (tail Δ a)⁻¹ • z (a : Γ ⧸ Δ), fun a δ => by
    dsimp only
    rw [tail_mul, mul_inv_rev, mul_smul, QuotientGroup.mk_mul_of_mem _ δ.property]⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change (tail Δ a)⁻¹ • f.val (Quotient.out (a : Γ ⧸ Δ)) = f.val a
    rw [← f.property]
    simp [tail]
  right_inv z := by
    funext i
    change (tail Δ i.out)⁻¹ • z (i.out : Γ ⧸ Δ) = z i
    have h : tail Δ i.out = 1 := by
      apply Subtype.ext
      simp only [tail, Quotient.out_eq', inv_mul_cancel, Subgroup.coe_one]
    rw [h, inv_one, one_smul]
    exact congrArg z (Quotient.out_eq' i)
  continuous_toFun := continuous_pi fun i => (continuous_apply i.out).comp continuous_subtypeVal
  continuous_invFun := (continuous_pi fun a : Γ =>
    (continuous_apply (a : Γ ⧸ Δ)).const_smul (tail Δ a)⁻¹).subtype_mk _

theorem surjective_eval : Function.Surjective (eval : Coind Δ X → X) := by
  intro x
  refine ⟨(coords Δ X).symm (fun _ => tail Δ 1 • x), ?_⟩
  exact inv_smul_smul (tail Δ 1) x

instance [Nonempty X] : Nonempty (Coind Δ X) := ⟨(coords Δ X).symm (fun _ => Classical.arbitrary X)⟩
instance [Nontrivial X] : Nontrivial (Coind Δ X) := surjective_eval.nontrivial
instance [CompactSpace X] : CompactSpace (Coind Δ X) := (coords Δ X).symm.compactSpace
instance [Countable Γ] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologicalSpace.MetrizableSpace (Coind Δ X) := by
  let _ : Countable (Γ ⧸ Δ) := QuotientGroup.mk_surjective.countable
  exact (coords Δ X).isEmbedding.metrizableSpace
instance [TotallyDisconnectedSpace X] : TotallyDisconnectedSpace (Coind Δ X) :=
  inferInstanceAs (TotallyDisconnectedSpace {f : Γ → X // ∀ γ : Γ, ∀ δ : Δ, f (γ * (δ : Γ)) = δ⁻¹ • f γ})

@[instance_reducible] def productAction (Δ : Subgroup Γ) (X : Type*) [TopologicalSpace X] [MulAction Δ X]
    [ContinuousConstSMul Δ X] : MulAction Γ (Γ ⧸ Δ → X) where
  smul g z := coords Δ X (g • (coords Δ X).symm z)
  one_smul z := by change coords Δ X ((1 : Γ) • (coords Δ X).symm z) = z; simp
  mul_smul g h z := by
    change coords Δ X ((g*h) • (coords Δ X).symm z) = coords Δ X (g • (coords Δ X).symm (coords Δ X (h • (coords Δ X).symm z)))
    simp [mul_smul]

section
local instance : MulAction Γ (Γ ⧸ Δ → X) := productAction Δ X

theorem product_continuous : ContinuousConstSMul Γ (Γ ⧸ Δ → X) :=
  ⟨fun g => (coords Δ X).continuous.comp
    ((continuous_const_smul g).comp (coords Δ X).symm.continuous)⟩

theorem coords_smul (g : Γ) (f : Coind Δ X) : coords Δ X (g • f) = g • coords Δ X f := by
  change _ = coords Δ X (g • (coords Δ X).symm (coords Δ X f))
  rw [Homeomorph.symm_apply_apply]

theorem coordinates_permuted (g : Γ) :
    ∃ (σ : Equiv.Perm (Γ ⧸ Δ)) (d : Γ ⧸ Δ → Δ), ∀ (x : Γ ⧸ Δ → X) i,
      (g • x) i = d i • x (σ i) := by
  refine ⟨MulAction.toPerm g⁻¹, fun i => (tail Δ (g⁻¹ * i.out))⁻¹, fun x i => ?_⟩
  change (tail Δ (g⁻¹ * i.out))⁻¹ • x (QuotientGroup.mk (g⁻¹ * i.out)) = (tail Δ (g⁻¹ * i.out))⁻¹ • x (g⁻¹ • i)
  have hx : (QuotientGroup.mk (g⁻¹ * i.out) : Γ ⧸ Δ) = g⁻¹ • i := by
    change g⁻¹ • (QuotientGroup.mk i.out : Γ ⧸ Δ) = _
    exact congrArg (fun u : Γ ⧸ Δ => g⁻¹ • u) (Quotient.out_eq' i)
  rw [hx]

end
end Coind
end Paper5
