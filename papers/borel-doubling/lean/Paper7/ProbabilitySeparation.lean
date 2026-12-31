import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Paper 7, §2.2. Separation of the subspace of differences

The subspace is described by finite sums, with the real coefficients
absorbed into the functions. Separate directly from an open cone using
the asymmetric Hahn–Banach theorem. Negating the cone gives the orientation
of the separating functional used in the manuscript.
-/

noncomputable section

open Set

namespace Paper7.Flow

section Sums

/-- The finite sums of differences constitute a real vector subspace. -/
def differences (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] :
    Submodule ℝ C(X,ℝ) where
  carrier := {f | ∃ (m : ℕ) (s : Fin m → G) (u : Fin m → C(X,ℝ)),
    ∀ x, f x = ∑ i, (u i x - u i ((s i)⁻¹ • x))}
  zero_mem' := by
    refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    simp
  add_mem' := by
    rintro f g ⟨m,s,u,hf⟩ ⟨n,t,v,hg⟩
    refine ⟨m+n, Fin.addCases s t, Fin.addCases u v, ?_⟩
    intro x
    rw [add_apply, hf x, hg x, Fin.sum_univ_add (a := m) (b := n)]
    simp only [Fin.addCases_left, Fin.addCases_right]
  smul_mem' := by
    rintro c f ⟨m,s,u,hf⟩
    refine ⟨m,s,fun i => c • u i, ?_⟩
    intro x
    simp only [smul_apply, smul_eq_mul, hf, Finset.mul_sum, mul_sub]

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- A single difference, using the inverse of g as the label. -/
theorem difference_mem [ContinuousConstSMul G X] (g : G) (f : C(X,ℝ)) :
    f - f.comp ⟨fun x => g • x, continuous_const_smul g⟩ ∈ differences G X := by
  refine ⟨1, fun _ => g⁻¹, fun _ => f, ?_⟩
  intro x
  simp

/-- The additive shift by the uniform norm makes every summand nonnegative. -/
theorem nonnegative_sum [CompactSpace X] {f : C(X,ℝ)} (hf : f ∈ differences G X)
    (hp : ∀ x, 0 < f x) :
    ∃ (m : ℕ) (s : Fin m → G) (u : Fin m → C(X,ℝ)),
      (∀ i x, 0 ≤ u i x) ∧ ∀ x, 0 < ∑ i, (u i x - u i ((s i)⁻¹ • x)) := by
  obtain ⟨m,s,u,h⟩ := hf
  refine ⟨m,s,fun i => u i + ContinuousMap.const X ‖u i‖, ?_, ?_⟩
  · intro i x
    have hn := (u i).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hn
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans hn)
  · intro x
    simpa only [add_apply, ContinuousMap.const_apply,
      add_sub_add_right_eq_sub, ← h x] using hp x

end Sums

section Separation

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- Hahn–Banach produces a positive functional vanishing on the subspace.
No closure hypothesis is needed since the other side is open. -/
theorem separate (V : Submodule ℝ C(X,ℝ))
    (miss : ¬ ∃ f ∈ V, ∀ x, 0 < f x) :
    ∃ L : StrongDual ℝ C(X,ℝ), 0 < L 1 ∧
      (∀ f : C(X,ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧ ∀ f ∈ V, L f = 0 := by
  let U : Set C(X,ℝ) := {f | ∀ x, f x < 0}
  have ho : IsOpen U := by
    simpa [U, MapsTo] using
      (ContinuousMap.isOpen_setOfPred_mapsTo (X := X) isCompact_univ
        (isOpen_Iio (a := (0:ℝ))))
  have hc : Convex ℝ U := by
    intro f hf g hg a b ha hb hab x
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with e | e
    · have h : b = 1 := by linarith
      simpa [← e, h] using hg x
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg e (hf x))
        (mul_nonpos_of_nonneg_of_nonpos hb (hg x).le)
  have hd : Disjoint U (V : Set C(X,ℝ)) := by
    apply Set.disjoint_left.mpr
    intro f hf hv
    exact miss ⟨-f, V.neg_mem hv, fun x => neg_pos.mpr (hf x)⟩
  obtain ⟨L,r,hU,hV⟩ := geometric_hahn_banach_open hc ho V.convex hd
  have hr : r ≤ 0 := by simpa using hV 0 V.zero_mem
  have h1 : 0 < L 1 := by
    have h := (hU (-1) (fun _ => neg_neg_of_pos zero_lt_one)).trans_le hr
    rwa [map_neg, neg_neg_iff_pos] at h
  refine ⟨L,h1,?_,?_⟩
  · intro f hf
    by_contra! bad
    let a := L 1 / (-L f)
    have ha : 0 < a := div_pos h1 (neg_pos.mpr bad)
    have hu : -(1 + a • f) ∈ U := by
      intro x
      change -(1 + a * f x) < 0
      exact neg_neg_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le (hf x)))
    have h := (hU _ hu).trans_le hr
    rw [map_neg, map_add, map_smul, smul_eq_mul] at h
    have eq : a * (-L f) = L 1 := div_mul_cancel₀ _ (neg_pos.mpr bad).ne'
    linarith only [h, eq]
  · intro f hf
    by_contra hne
    have h := hV _ (V.smul_mem ((r-1) / L f) hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
    linarith

end Separation
end Paper7.Flow
