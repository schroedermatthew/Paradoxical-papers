import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Star.BigOperators
import Paper8.TowerDefs

/-! §1.2. The isometries in any unital covariant representation.
Only the relations for real continuous functions and the group unitaries
are needed, so the calculation works in a star ring. -/

noncomputable section
namespace Paper8
namespace Covariant

variable {G X R : Type} [Group G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [Ring R] [StarRing R]

def shift (g : G) (a : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => a (g⁻¹ • x), a.continuous.comp (continuous_const_smul _)⟩

/-- A finite sum with left coefficients vanishing off V. -/
def Over (φ : C(X, ℝ) →+* R) (V : Set X) (s : R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → C(X, ℝ)) (b : I → R),
    (∀ i x, a i x ≠ 0 → x ∈ V) ∧ s = ∑ i, φ (a i) * b i

variable (φ : C(X, ℝ) →+* R) (real : ∀ a, star (φ a) = φ a)
    (u : G → R) (unit : ∀ g, star (u g) * u g = 1)
    (cov : ∀ g a, u g * φ a = φ (shift g a) * u g)

omit [CompactSpace X] in
include real in
private theorem cross (a b : C(X, ℝ)) (v w : R)
    (dis : ∀ x, a x ≠ 0 → b x ≠ 0 → False) :
    star (φ a * v) * (φ b * w) = 0 := by
  have h : a * b = 0 := by
    ext x
    change a x * b x = 0
    by_cases ha : a x = 0
    · rw [ha, zero_mul]
    rw [show b x = 0 from by_contra (dis x ha), mul_zero]
  rw [star_mul, real, mul_assoc, ← mul_assoc (φ a), ← map_mul, h, map_zero, zero_mul, mul_zero]

omit [CompactSpace X] in
include real in
theorem orthogonal {V W : Set X} {s t : R} (hs : Over φ V s) (ht : Over φ W t)
    (dis : Disjoint V W) : star s * t = 0 := by
  obtain ⟨I, _, a, v, ha, rfl⟩ := hs
  obtain ⟨J, _, b, w, hb, rfl⟩ := ht
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ =>
    cross φ real _ _ _ _ fun x hi hj => Set.disjoint_left.mp dis (ha i x hi) (hb j x hj)

/-- Write the partition as a sum of squares. -/
private theorem squares {I : Type} [Fintype I] (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i) :
    ∃ a : I → C(X, ℝ), (∀ i x, a i x ≠ 0 → x ∈ U i) ∧ ∑ i, a i * a i = 1 := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ => Set.mem_iUnion.mpr (cover x))
  let a (i : I) : C(X, ℝ) := ⟨fun x => Real.sqrt (f i x), (f i).continuous.sqrt⟩
  have ha (i : I) (x : X) : a i x * a i x = f i x := Real.mul_self_sqrt (f.nonneg i x)
  refine ⟨a, ?_, ?_⟩
  · intro i x hx
    apply hf i
    exact subset_closure (show f i x ≠ 0 by rw [← ha]; exact mul_ne_zero hx hx)
  · ext x
    rw [sum_apply]
    simp only [mul_apply, ha, one_apply]
    exact f.sum_finsupport' (Set.mem_univ x) (Finset.subset_univ _)

include real unit cov in
/-- The sum of the translated square roots has initial projection one. -/
theorem isometry {V : Set X} (hc : Compares G V) :
    ∃ s : R, star s * s = 1 ∧ Over φ V s := by
  classical
  obtain ⟨I, _, U, g, ho, cover, inside, sep⟩ := hc
  obtain ⟨a, ha, sum⟩ := squares U ho cover
  let r (i : I) := u (g i) * φ (a i)
  have left (i : I) : r i = φ (shift (g i) (a i)) * u (g i) := cov _ _
  have located (i : I) (x : X) (h : shift (g i) (a i) x ≠ 0) :
      (g i)⁻¹ • x ∈ U i := ha i _ h
  refine ⟨∑ i, r i, ?_, I, inferInstance, fun i => shift (g i) (a i), fun i => u (g i), ?_,
    Finset.sum_congr rfl (fun i _ => left i)⟩
  · rw [star_sum, Finset.sum_mul]
    have total : ∑ i, φ (a i * a i) = 1 := by rw [← map_sum, sum, map_one]
    refine Eq.trans (Finset.sum_congr rfl ?_) total
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · unfold r
      rw [star_mul, real, mul_assoc, ← mul_assoc (star (u _)), unit, one_mul, map_mul]
    · intro j _ hji
      rw [left i, left j]
      apply cross φ real
      intro x hi hj
      exact hji (sep j i _ _ (located j x hj) (located i x hi) (by rw [smul_inv_smul, smul_inv_smul]))
    · simp
  · intro i x h
    simpa only [smul_inv_smul] using inside i _ (located i x h)

include real unit cov in
/-- The two isometries witnessing proper infiniteness of the unit. -/
theorem pair [Nontrivial X] (hc : ∀ V : Set X, IsOpen V → V.Nonempty → Compares G V) :
    ∃ s t : R, star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0 := by
  obtain ⟨x, y, h⟩ := exists_pair_ne X
  obtain ⟨V, W, hv, hw, hx, hy, hd⟩ := t2_separation h
  obtain ⟨s, hs, sv⟩ := isometry φ real u unit cov (hc V hv ⟨x, hx⟩)
  obtain ⟨t, ht, tw⟩ := isometry φ real u unit cov (hc W hw ⟨y, hy⟩)
  exact ⟨s, t, hs, ht, orthogonal φ real sv tw hd⟩

end Covariant
end Paper8
