import Paper5.Period
import Paper1.ClopenCover

/-!
# The flow identity (27)

Use coordinates `f x s` for the directed edge from `x` to `x * s`, padding
coordinates outside the generating set by zero. Taking the positive part
at every generator treats involutions and inverse pairs uniformly.
-/

namespace Paper5

open Set

variable {Γ : Type*} [Group Γ]

/-- The identity only needs the values at edges incident to the identity. -/
theorem flow_difference {X : Type*} [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] {S : Finset Γ} (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (k : ℤ) (f : Γ → C(X, ℤ))
    (hskew : ∀ s ∈ S, ∀ x : X, f s (s • x) = -f s⁻¹ x)
    (hdiv : ∀ x, ∑ s ∈ S, f s x = k) :
    k • (1 : C(X, ℤ)) ∈ differences Γ X := by
  let p : Γ → C(X, ℤ) := fun s =>
    ⟨fun x => max (f s x) 0, (f s).continuous.max continuous_const⟩
  have he : k • (1 : C(X, ℤ)) = ∑ s ∈ S, (p s - pull s (p s)) := by
    ext x
    have h : ∑ s ∈ S, p s (s • x) = ∑ s ∈ S, max (-f s x) 0 := by
      refine Finset.sum_nbij' Inv.inv Inv.inv hsym hsym
        (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
      intro s hs
      change max (f s (s • x)) 0 = max (-f s⁻¹ x) 0
      rw [hskew s hs x]
    simp only [zsmul_eq_mul, mul_one,
      sum_apply, sub_apply, pull_apply, Finset.sum_sub_distrib, h]
    rw [← hdiv x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    change f s x = max (f s x) 0 - max (-f s x) 0
    omega
  rw [he]
  exact (differences Γ X).sum_mem fun _ _ => sub_pull_mem _ _

/-- The space of bounded integral flows of constant divergence on the
right Cayley graph. -/
def FlowSpace (S : Finset Γ) (k M : ℤ) :=
  {f : Γ → Γ → Set.Icc (-M) M //
    (∀ x s, s ∉ S → (f x s).1 = 0) ∧
    (∀ x, ∀ s ∈ S, (f (x * s) s⁻¹).1 = -(f x s).1) ∧
    (∀ x, ∑ s ∈ S, (f x s).1 = k)}

namespace FlowSpace

variable {S : Finset Γ} {k M : ℤ}

instance : TopologicalSpace (FlowSpace S k M) := instTopologicalSpaceSubtype

instance : CompactSpace (FlowSpace S k M) := by
  have he (x s : Γ) : Continuous (fun f : Γ → Γ → Set.Icc (-M) M => (f x s).1) :=
    continuous_subtypeVal.comp ((continuous_apply s).comp (continuous_apply x))
  let T := {f : Γ → Γ → Set.Icc (-M) M |
    (∀ x s, s ∉ S → (f x s).1 = 0) ∧
    (∀ x, ∀ s ∈ S, (f (x * s) s⁻¹).1 = -(f x s).1) ∧
    (∀ x, ∑ s ∈ S, (f x s).1 = k)}
  have hT : IsClosed T := by
    simp only [T, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun x => isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_eq (he x s) continuous_const
    · exact isClosed_iInter fun x => isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_eq (he (x * s) s⁻¹) (he x s).neg
    · exact isClosed_iInter fun x => isClosed_eq
        (continuous_finsetSum S (fun s _ => he x s)) continuous_const
  exact isCompact_iff_compactSpace.mp hT.isCompact

instance : MulAction Γ (FlowSpace S k M) where
  smul g f := ⟨fun x => f.1 (g⁻¹ * x), fun x => f.2.1 _,
    fun x s hs => by
      dsimp only
      rw [← mul_assoc]
      exact f.2.2.1 _ _ hs, fun x => f.2.2.2 _⟩
  one_smul f := by
    apply Subtype.ext
    funext x
    change f.1 ((1 : Γ)⁻¹ * x) = f.1 x
    simp
  mul_smul g h f := by
    apply Subtype.ext
    funext x
    change f.1 ((g * h)⁻¹ * x) = f.1 (h⁻¹ * (g⁻¹ * x))
    simp only [mul_inv_rev, mul_assoc]

theorem continuous_at_vertex (x : Γ) :
    Continuous (fun f : FlowSpace S k M => f.1 x) :=
  (continuous_apply x).comp continuous_subtypeVal

instance : ContinuousConstSMul Γ (FlowSpace S k M) where
  continuous_const_smul g :=
    (continuous_pi fun x => continuous_at_vertex (S := S) (k := k) (M := M) (g⁻¹ * x)).subtype_mk _

/-- Equation (27) on every invariant subspace, whether closed or not. -/
theorem divergence_mem (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (Y : SubMulAction Γ (FlowSpace S k M)) :
    k • (1 : C(Y, ℤ)) ∈ differences Γ Y := by
  let f : Γ → C(Y, ℤ) := fun s => ⟨fun y => (y.1.1 1 s).1,
    continuous_subtypeVal.comp ((continuous_apply s).comp
      ((continuous_at_vertex 1).comp continuous_subtypeVal))⟩
  apply flow_difference hsym k f
  · intro s hs y
    change (y.1.1 (s⁻¹ * 1) s).1 = -(y.1.1 1 s⁻¹).1
    simpa only [mul_one, one_mul, inv_inv] using y.1.2.2.1 1 s⁻¹ (hsym s hs)
  · intro y
    exact y.1.2.2.2 1

theorem period_dvd (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (Y : SubMulAction Γ (FlowSpace S k M)) : (period Γ Y : ℤ) ∣ k :=
  (period_dvd_iff Γ Y k).mpr (divergence_mem hsym Y)

end FlowSpace

end Paper5
