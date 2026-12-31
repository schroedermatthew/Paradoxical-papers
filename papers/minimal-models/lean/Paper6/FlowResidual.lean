import Paper6.FlowExterior
import Paper6.FlowNetwork

/-! # §7.1. The numerical inputs from protected-edge counts

Only the incident traversals into the protected set contribute to the old
divergence at an exterior site. The estimate applies unchanged to each
lifted site in Case II, with C = 1 and target q or q + 1.
-/

noncomputable section
namespace Paper6.Flow
open Classical Finset

/-- The residual estimate for either family, given the bound on its
required divergence and the list of incident prescribed traversals. -/
theorem residual_bound {E : Type} {C p : ℤ} {q h : ℕ} (hc : 0 ≤ C)
    (hp : |p| ≤ ((q : ℤ)+1)*C) (U : Finset E) (hu : U.card ≤ h)
    (a : E → ℤ) (ha : ∀ e ∈ U, |a e| ≤ C) :
    |p - ∑ e ∈ U, a e| ≤ ((q : ℤ)+1+h)*C := by
  have hs : |∑ e ∈ U, a e| ≤ (h : ℤ)*C := by
    apply (abs_sum_le_sum_abs _ _).trans
    have ht := sum_le_sum ha
    rw [sum_const,nsmul_eq_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hu) hc)
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add hp hs)

namespace Graph
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n ℓ : ℕ} (A : Graph Γ X n ℓ) (S : Finset Γ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H) (P : Set X)

local notation "G" => A.network S hs H inc stay

/-- Traversals from the root whose other endpoint is protected. -/
def protectedTargets (x : X) :=
  ((G x).out 1).filter fun e => ((G x).dst e)⁻¹ • x ∈ P

theorem blocked_le (x : X) :
    (univ.filter fun i => A.step i x • x ∈ P).card ≤
      (A.protectedTargets S hs H inc stay P x).card := by
  let j (i : Fin n) : Traversal Γ S n := Sum.inr (1,i,true)
  refine card_le_card_of_injOn j ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨((G x).mem _ _).mpr rfl,?_⟩
    change (A.endAt x 1 i)⁻¹ • x ∈ P
    simpa [endAt] using (mem_filter.mp hi).2
  exact fun i _ t _ e => by simpa [j] using e

/-- Case I: the bound in (14), correctness on protected vertices and
the tentative edge values supply all numerical inputs to the update. -/
def exteriorOfIncident (q h : ℕ) {k C : ℤ} (cap : 1 ≤ C) (hk : |k| ≤ C)
    (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
    (bound : ∀ x ∉ P, (A.protectedTargets S hs H inc stay P x).card ≤ h)
    (f : X → Traversal Γ S n → ℤ) (hf : ∀ x e, |f x e| ≤ C)
    (inside : ∀ x ∈ P, (G x).divergence (f x) 1 = k)
    (zero : ∀ x ∉ P, ∀ e ∈ (G x).out 1, ((G x).dst e)⁻¹ • x ∉ P → f x e = 0) :
    A.Exterior P where
  C := C
  pos := cap
  q := q
  h := h
  large := big
  blocked x hx := (A.blocked_le S hs H inc stay P x).trans (bound x hx)
  r x := k - (G x).divergence (f x) 1
  inside x hx := sub_eq_zero.mpr (inside _ hx).symm
  outside x hx := by
    have he : ∑ e ∈ A.protectedTargets S hs H inc stay P x, f x e = (G x).divergence (f x) 1 := by
      refine sum_subset (filter_subset _ _) fun e he hn => zero x hx _ he ?_
      exact fun h => hn (mem_filter.mpr ⟨he,h⟩)
    have hc : 0 ≤ C := by omega
    rw [← he]
    exact residual_bound hc
      (hk.trans (le_mul_of_one_le_left hc (by simp))) _ (bound x hx) _ (fun _ _ => hf _ _)

end Graph
end Paper6.Flow
