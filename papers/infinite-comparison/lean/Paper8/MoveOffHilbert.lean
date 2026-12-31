import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.GroupTheory.GroupAction.Basic

/-! §5.2. Displacement of finite sets by minimizing norm on the closed
convex hull of translates of an indicator in the real Hilbert space ℓ². -/

noncomputable section
open scoped ENNReal
namespace Paper8
namespace Displacement

abbrev Space (I : Type) := lp (fun _ : I => ℝ) 2

variable {Q I : Type} [Group Q] [MulAction Q I]

/-- Reindex a square-summable family along a permutation of coordinates. -/
def shift (q : Q) : Space I →ₗᵢ[ℝ] Space I where
  toFun f := ⟨fun i => f (q • i), by
    apply Memℓp.of_summable (by simp)
    exact ((MulAction.toPerm q : Equiv.Perm I).summable_iff).mpr
      (Memℓp.summable (by simp) f.memℓp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp) f]
    exact congrArg (fun x : ℝ => x ^ (1 / (2 : ℝ≥0∞).toReal))
      ((MulAction.toPerm q : Equiv.Perm I).tsum_eq fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

/-- The parallelogram identity forces uniqueness of the least-norm point. -/
lemma unique_min {K : Set (Space I)} (hc : Convex ℝ K) {u v : Space I}
    (hu : u ∈ K) (hv : v ∈ K) (he : ‖u‖ = ‖v‖)
    (hm : ∀ w ∈ K, ‖u‖ ≤ ‖w‖) : u = v := by
  have hl := hm _ (hc.midpoint_mem hu hv)
  rw [midpoint_eq_smul_add, invOf_eq_inv, norm_smul, Real.norm_of_nonneg (by positivity)] at hl
  have hl' : 2 * ‖u‖ ≤ ‖u + v‖ := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hl' 2
  have hp := parallelogram_law_with_norm ℝ u v
  rw [← he] at hp
  by_contra hne
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith

/-- A shift-invariant square-summable vector vanishes on every infinite orbit. -/
lemma invariant_zero (ho : ∀ i : I, (MulAction.orbit Q i).Infinite)
    {f : Space I} (hf : ∀ q : Q, shift q f = f) : f = 0 := by
  apply lp.ext
  funext i
  change f i = 0
  by_contra hn
  have he (j : MulAction.orbit Q i) : f j = f i := by
    obtain ⟨q, hq⟩ := j.property
    rw [← hq]
    exact congrArg (fun w : Space I => w i) (hf q)
  have h := (Memℓp.summable (by simp) f.memℓp).comp_injective
    (Subtype.val_injective (p := fun j => j ∈ MulAction.orbit Q i))
  have hs : Summable fun _ : MulAction.orbit Q i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal :=
    h.congr fun j => by simp only [Function.comp_apply, he]
  exact ho i (Set.finite_coe_iff.mp (Finite.of_summable_const
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _) hs))

/-- The orbit's closed convex hull contains zero. -/
lemma zero_mem (ho : ∀ i : I, (MulAction.orbit Q i).Infinite) (f : Space I) :
    (0 : Space I) ∈ closure (convexHull ℝ (Set.range fun q : Q => shift q f)) := by
  let A := Set.range fun q : Q => shift q f
  let K := closure (convexHull ℝ A)
  have hc : Convex ℝ K := (convex_convexHull ℝ A).closure
  have hn : K.Nonempty :=
    ⟨shift (1 : Q) f, subset_closure (subset_convexHull ℝ A (Set.mem_range_self 1))⟩
  obtain ⟨u, hu, hm⟩ := exists_norm_eq_iInf_of_complete_convex hn
    isClosed_closure.isComplete hc 0
  have hmin (w : Space I) (hw : w ∈ K) : ‖u‖ ≤ ‖w‖ := by
    have h := hm.trans_le (ciInf_le
      ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨w, hw⟩ : K))
    simpa using h
  have fixed (q : Q) : shift q u = u := by
    have hA : Set.MapsTo (shift q) A A := by
      rintro _ ⟨r, rfl⟩
      refine ⟨r * q, lp.ext (funext fun i => ?_)⟩
      change f ((r * q) • i) = f (r • q • i)
      rw [mul_smul]
    have hC : Set.MapsTo (shift q) (convexHull ℝ A) (convexHull ℝ A) :=
      convexHull_min (t := (shift q) ⁻¹' convexHull ℝ A)
        (fun _ h => subset_convexHull ℝ A (hA h))
        ((convex_convexHull ℝ A).is_linear_preimage
          (shift (I := I) q).toLinearMap.isLinear)
    exact (unique_min hc hu (hC.closure (shift q).continuous hu)
      ((shift q).norm_map u).symm hmin).symm
  rwa [invariant_zero ho fixed] at hu

/-- The indicator of a finite set is square-summable. -/
def indicator [DecidableEq I] (T : Finset I) : Space I :=
  ⟨fun i => if i ∈ T then 1 else 0, by
    apply Memℓp.of_summable (by simp)
    apply summable_of_ne_finset_zero (s := T)
    intro i hi
    simp [hi]⟩

/-- Pairing with the indicator of S is the sum of the S-coordinates. -/
def mass (S : Finset I) : Space I →L[ℝ] ℝ :=
  ∑ i ∈ S, lp.evalCLM ℝ (fun _ : I => ℝ) 2 i

lemma mass_eq (S : Finset I) (f : Space I) : mass S f = ∑ i ∈ S, f i := by
  rw [mass, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- The finite sum is the inner product used in the separation argument. -/
lemma mass_inner [DecidableEq I] (S : Finset I) (f : Space I) :
    mass S f = inner ℝ f (indicator S) := by
  rw [mass_eq, lp.inner_eq_tsum, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    change f i = inner ℝ (f i) (if i ∈ S then (1 : ℝ) else 0)
    rw [Real.inner_apply, ite_eq_left hi, mul_one]
  · intro i hi
    change inner ℝ (f i) (if i ∈ S then (1 : ℝ) else 0) = 0
    rw [Real.inner_apply, ite_eq_right hi, mul_zero]

end Displacement

open Displacement

/-- §5.2. A common translate separating two finite sets, using the
least-norm point of the closed convex hull of the translated indicators. -/
theorem move_off_hilbert {Q I : Type} [Group Q] [MulAction Q I]
    (ho : ∀ i : I, (MulAction.orbit Q i).Infinite) (T S : Finset I) :
    ∃ r : Q, ∀ i ∈ T, r • i ∉ S := by
  classical
  by_contra! hit
  let A := Set.range fun q : Q => shift q (indicator T)
  have lower : A ⊆ {f : Space I | 1 ≤ mass S f} := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨i, hi, hS⟩ := hit q⁻¹
    change 1 ≤ mass S (shift q (indicator T))
    rw [mass_eq]
    change 1 ≤ ∑ j ∈ S, if q • j ∈ T then (1 : ℝ) else 0
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      if q • j ∈ T then (1 : ℝ) else 0) (fun _ _ => by split <;> norm_num) hS)
    simp [hi]
  have hcl : closure (convexHull ℝ A) ⊆ {f : Space I | 1 ≤ mass S f} :=
    closure_minimal (convexHull_min lower
      (convex_halfSpace_ge (mass S).toLinearMap.isLinear 1))
      (isClosed_le continuous_const (mass S).continuous)
  have h : 1 ≤ mass S 0 := hcl (zero_mem ho (indicator T))
  rw [mass_inner, inner_zero_left] at h
  exact not_le_of_gt zero_lt_one h

end Paper8
