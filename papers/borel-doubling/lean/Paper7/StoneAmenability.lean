import Mathlib.Analysis.Normed.Lp.lpSpace
import Paper7.StonePack

/-!
# Paper 7, §2.3. Topological amenability and equivariant pullback

The probability vectors take values in Mathlib's real ℓ¹ space, so
continuity is in norm. Translation by g takes the coefficient at t
from the old coefficient at g⁻¹ t.
-/

noncomputable section
open scoped lp ENNReal
namespace Paper7.Stone

/-- Left translation reindexes the absolutely summable family. -/
def translate {G : Type} [Group G] (g : G) (p : ℓ¹(G, ℝ)) : ℓ¹(G, ℝ) := by
  refine ⟨fun t => p (g⁻¹ * t),?_⟩
  have h : 0 < (1 : ℝ≥0∞).toReal := by simp
  apply (memℓp_gen_iff h).mpr
  exact (Equiv.mulLeft g⁻¹).summable_iff.mpr ((lp.memℓp p).summable h)

@[simp] theorem translate_apply {G : Type} [Group G] (g : G) (p : ℓ¹(G, ℝ)) (t : G) :
    translate g p t = p (g⁻¹ * t) := rfl

/-- The norm in the amenability test is the sum of the absolute
coordinate errors, with convergence included. -/
theorem error_hasSum {G : Type} [Group G] (g : G) (p q : ℓ¹(G, ℝ)) :
    HasSum (fun t => |p t - q (g⁻¹ * t)|) ‖p - translate g q‖ := by
  simpa [Real.norm_eq_abs,FunLike.coe_sub] using
    lp.hasSum_norm (p := 1) (by simp) (p - translate g q)

def Amenable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ (E : Finset G) (δ : ℝ), 0 < δ →
    ∃ p : X → ℓ¹(G, ℝ), Continuous p ∧ (∀ x t, 0 ≤ p x t) ∧
      (∀ x, HasSum (p x) 1) ∧ ∀ g ∈ E, ∀ x, ‖p (g • x) - translate g (p x)‖ < δ

namespace Amenable
variable {G X Y : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- In particular this applies to the map from the Stone space to K. -/
theorem pullback [TopologicalSpace Y] [MulAction G Y] (a : Amenable G X)
    (π : Y → X) (c : Continuous π) (eq : ∀ (g : G) y, π (g • y) = g • π y) :
    Amenable G Y := by
  intro E δ hδ
  obtain ⟨p,cp,hp,hs,ht⟩ := a E δ hδ
  refine ⟨p ∘ π,cp.comp c,fun y => hp (π y),fun y => hs (π y),?_⟩
  intro g hg y
  simpa only [Function.comp_apply,eq] using ht g hg (π y)

/-- For a finite group the constant uniform probability is exactly invariant. -/
theorem finite_group (G X : Type) [Group G] [Finite G] [TopologicalSpace X] [MulAction G X] :
    Amenable G X := by
  let := Fintype.ofFinite G
  let w := (Fintype.card G : ℝ)⁻¹
  let p : ℓ¹(G, ℝ) := ⟨fun _ => w,Memℓp.all _⟩
  have h : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have total : HasSum p 1 := by
    have one : ∑ _g : G, w = 1 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ h.ne'
    rw [← one]
    exact hasSum_fintype _
  intro E δ hδ
  refine ⟨fun _ => p,continuous_const,fun _ _ => inv_nonneg.mpr h.le,fun _ => total,?_⟩
  intro g _ x
  have fixed : translate g p = p := lp.ext (funext fun _ => rfl)
  simpa only [fixed,sub_self,norm_zero] using hδ

end Amenable
end Paper7.Stone
