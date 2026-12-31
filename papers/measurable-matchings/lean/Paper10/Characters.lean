import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure

/-!
# Paper 10: the characters of a product of circles (Section 9)

For a countable set `ι` the characters of the compact group `(ℝ / ℤ) ^ ι` correspond to the functions `n : ι → ℤ` with finite support. They form
an orthonormal basis of `L²` (`chrBasis`). The proof is the one that Mathlib gives for finite products: the characters are orthonormal, and their
linear combinations are dense by the theorem of Stone and Weierstrass.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal ComplexConjugate

variable {ι : Type*}

variable (ι) in
/-- The product of the Haar measures of total mass one. -/
noncomputable def torMeasure : Measure (ι → UnitAddCircle) := Measure.infinitePi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure (torMeasure ι) := by rw [torMeasure]; infer_instance

/-- The character that belongs to `n`. -/
noncomputable def chr (n : ι →₀ ℤ) : C(ι → UnitAddCircle, ℂ) where
  toFun x := n.prod fun i k => AddCircle.fourier k (x i)
  continuous_toFun := by unfold Finsupp.prod; fun_prop

theorem chr_apply (n : ι →₀ ℤ) (x : ι → UnitAddCircle) : chr n x = n.prod fun i k => AddCircle.fourier k (x i) := rfl

theorem chr_zero : chr (0 : ι →₀ ℤ) = 1 := by
  ext x; exact Finsupp.prod_zero_index (h := fun i k => (AddCircle.fourier k (x i) : ℂ))

theorem chr_add (m n : ι →₀ ℤ) (x : ι → UnitAddCircle) : chr (m + n) x = chr m x * chr n x := by
  classical
  exact Finsupp.prod_add_index' (h := fun i k => (AddCircle.fourier k (x i) : ℂ)) (fun i => AddCircle.fourier_zero) fun i k l => AddCircle.fourier_add

theorem chr_neg (n : ι →₀ ℤ) (x : ι → UnitAddCircle) : chr (-n) x = conj (chr n x) := by
  rw [chr_apply, chr_apply, Finsupp.prod_neg_index (h := fun i k => (AddCircle.fourier k (x i) : ℂ)) fun i => AddCircle.fourier_zero, Finsupp.prod, Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => AddCircle.fourier_neg

theorem chr_single (i : ι) (x : ι → UnitAddCircle) : chr (Finsupp.single i 1) x = AddCircle.fourier 1 (x i) :=
  Finsupp.prod_single_index (h := fun i k => (AddCircle.fourier k (x i) : ℂ)) AddCircle.fourier_zero

theorem integral_fourier {k : ℤ} (hk : k ≠ 0) : ∫ t : UnitAddCircle, AddCircle.fourier k t ∂AddCircle.haarAddCircle = 0 := by
  have h1 := orthonormal_iff_ite.1 (AddCircle.orthonormal_fourier (T := 1)) 0 k
  rw [ite_eq_right hk.symm, ContinuousMap.inner_toLp] at h1
  simpa using h1

/-- The integral of a nontrivial character is zero. -/
theorem integral_chr {n : ι →₀ ℤ} (hn : n ≠ 0) : ∫ x, chr n x ∂torMeasure ι = 0 := by
  classical
  let g : (n.support → UnitAddCircle) → ℂ := fun y => ∏ i : n.support, AddCircle.fourier (n i) (y i)
  have h1 : ∀ x, chr n x = g (n.support.restrict x) := fun x =>
    (Finset.prod_coe_sort n.support fun i => (AddCircle.fourier (n i) (x i) : ℂ)).symm
  have h2 : AEStronglyMeasurable g (Measure.pi fun _ : n.support => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_finsetProd _ fun i _ => (AddCircle.fourier (n i)).continuous.comp (continuous_apply i)
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), torMeasure,
    integral_restrict_infinitePi (μ := fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) h2,
    integral_fintype_prod_eq_prod (fun (i : n.support) (t : UnitAddCircle) => (AddCircle.fourier (n i) t : ℂ))]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hn
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (integral_fourier (Finsupp.mem_support_iff.1 hi))

variable (ι) in
/-- The algebra of the linear combinations of characters. -/
noncomputable def chrAlgebra : StarSubalgebra ℂ C(ι → UnitAddCircle, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range chr)
  star_mem' := by
    change Algebra.adjoin ℂ (range chr) ≤ star (Algebra.adjoin ℂ (range chr))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    refine Algebra.subset_adjoin ⟨-n, ?_⟩
    ext1 x
    simp only [chr_neg, starRingEnd_apply, ContinuousMap.star_apply]

theorem chrAlgebra_coe : (chrAlgebra ι).toSubalgebra.toSubmodule = Submodule.span ℂ (range chr) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, chr_zero⟩ ?_) Submodule.subset_span
  rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨m + n, by ext x; exact chr_add m n x⟩

theorem chrAlgebra_separatesPoints : (chrAlgebra ι).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  refine ⟨_, ⟨chr (Finsupp.single i 1), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩, ?_⟩
  change chr (Finsupp.single i 1) x ≠ chr (Finsupp.single i 1) y
  rw [chr_single, chr_single, AddCircle.fourier_one, AddCircle.fourier_one]
  exact fun h => hi (AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h))

theorem span_chr_closure : (Submodule.span ℂ (range (chr (ι := ι)))).topologicalClosure = ⊤ := by
  rw [← chrAlgebra_coe]
  exact congrArg (fun A : StarSubalgebra ℂ C(ι → UnitAddCircle, ℂ) => Subalgebra.toSubmodule A.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ chrAlgebra_separatesPoints)

variable [Countable ι]

/-- The characters as elements of `L²`. -/
noncomputable abbrev chrLp (n : ι →₀ ℤ) : Lp ℂ 2 (torMeasure ι) := ContinuousMap.toLp (E := ℂ) 2 (torMeasure ι) ℂ (chr n)

theorem orthonormal_chr : Orthonormal ℂ (chrLp (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  simp only [chrLp, ContinuousMap.inner_toLp, ← chr_neg, ← chr_add]
  split_ifs with h
  · simp only [h, add_neg_cancel, chr_zero]
    simp
  · exact integral_chr fun h1 => h (add_neg_eq_zero.1 h1).symm

theorem span_chrLp_closure : (Submodule.span ℂ (range (chrLp (ι := ι)))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← range_comp, Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (torMeasure ι) ℂ (p := 2) (by norm_num)).topologicalClosure_map_submodule span_chr_closure

/-- **The characters form a Hilbert basis.** -/
noncomputable def chrBasis : HilbertBasis (ι →₀ ℤ) ℂ (Lp ℂ 2 (torMeasure ι)) := HilbertBasis.mk orthonormal_chr span_chrLp_closure.ge

end Paper10
