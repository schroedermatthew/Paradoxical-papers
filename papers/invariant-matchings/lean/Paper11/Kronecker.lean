import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Paper 11: dense orbits of a rotation of the torus (used in Lemma 3)

If `1, a₁, …, a_d` are linearly independent over the rationals, then every orbit of the rotation of the torus by `(a₁, …, a_d)` is dense. This is
Kronecker's theorem. In the proof the distance to the closure of the orbit of zero is invariant under the rotation. Its Fourier coefficients
vanish except for the constant one, so the distance is constant and the orbit is dense.
-/

namespace Paper11

open Set MeasureTheory

open scoped ComplexConjugate

variable {d : Type*} [Fintype d]

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The value of a character at a real point. -/
theorem mFourier_coe (k : d → ℤ) (a : d → ℝ) :
    UnitAddTorus.mFourier k (fun i => (a i : UnitAddCircle)) = Complex.exp (2 * Real.pi * Complex.I * (∑ i, (k i : ℝ) * a i : ℝ)) := by
  change ∏ i, AddCircle.fourier (k i) (a i : UnitAddCircle) = _
  simp only [AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A continuous function that is invariant under the rotation is constant. -/
theorem const_of_invariant {a : d → ℝ} (ha : ∀ k : d → ℤ, k ≠ 0 → ∀ n : ℤ, ∑ i, (k i : ℝ) * a i ≠ n) (f : C(UnitAddTorus d, ℂ))
    (hf : ∀ x, f (x + fun i => (a i : UnitAddCircle)) = f x) (x y : UnitAddTorus d) : f x = f y := by
  set b : UnitAddTorus d := fun i => (a i : UnitAddCircle)
  have h1 : ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourierCoeff f k = 0 := fun k hk => by
    have h2 : UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourier (-k) b * UnitAddTorus.mFourierCoeff f k := by
      have h3 : UnitAddTorus.mFourierCoeff f k = ∫ t, UnitAddTorus.mFourier (-k) (t + b) • f (t + b) :=
        (integral_add_right_eq_self (μ := volume) (fun t => UnitAddTorus.mFourier (-k) t • f t) b).symm
      refine h3.trans ?_
      change _ = UnitAddTorus.mFourier (-k) b * ∫ t, UnitAddTorus.mFourier (-k) t • f t
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have h4 : UnitAddTorus.mFourier (-k) (t + b) = UnitAddTorus.mFourier (-k) b * UnitAddTorus.mFourier (-k) t := by
        change ∏ i, AddCircle.fourier ((-k) i) (t i + b i) = (∏ i, AddCircle.fourier ((-k) i) (b i)) * ∏ i, AddCircle.fourier ((-k) i) (t i)
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
      simp only [smul_eq_mul]
      rw [h4, hf t]; ring
    have h5 : UnitAddTorus.mFourier (-k) b ≠ 1 := fun h6 => by
      rw [mFourier_coe, Complex.exp_eq_one_iff] at h6
      obtain ⟨n, hn⟩ := h6
      have h7 : ((∑ i, ((-k) i : ℝ) * a i : ℝ) : ℂ) = n := by
        have h8 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        refine mul_left_cancel₀ h8 ?_
        rw [hn]; ring
      exact ha (-k) (neg_ne_zero.2 hk) n (by exact_mod_cast h7)
    by_contra h6
    exact h5 (mul_right_cancel₀ h6 (by rw [one_mul]; exact h2.symm))
  have h2 : Summable (UnitAddTorus.mFourierCoeff f) := summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset fun k hk => by
    by_contra h3
    exact hk (h1 k h3))
  have h3 := UnitAddTorus.hasSum_mFourier_series_of_summable h2
  have h4 : f = UnitAddTorus.mFourierCoeff f 0 • UnitAddTorus.mFourier (0 : d → ℤ) :=
    h3.unique (hasSum_single 0 fun k hk => by rw [h1 k hk]; ext t; simp)
  rw [h4]
  simp [UnitAddTorus.mFourier_zero]

/-- **Kronecker's theorem.** The orbit of zero under the rotation is dense. -/
theorem dense_orbit {a : d → ℝ} (ha : ∀ k : d → ℤ, k ≠ 0 → ∀ n : ℤ, ∑ i, (k i : ℝ) * a i ≠ n) :
    Dense (range fun n : ℤ => n • (fun i => (a i : UnitAddCircle) : UnitAddTorus d)) := by
  set b : UnitAddTorus d := fun i => (a i : UnitAddCircle)
  let K : AddSubgroup (UnitAddTorus d) := (AddSubgroup.zmultiples b).topologicalClosure
  have hK : IsClosed (K : Set (UnitAddTorus d)) := (AddSubgroup.zmultiples b).isClosed_topologicalClosure
  have hb : b ∈ K := AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples b)
  have hne : (K : Set (UnitAddTorus d)).Nonempty := ⟨0, K.zero_mem⟩
  let f : C(UnitAddTorus d, ℂ) := ⟨fun x => (Metric.infDist x K : ℂ), Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  have h1 : ∀ x, Metric.infDist (x + b) (K : Set (UnitAddTorus d)) = Metric.infDist x K := fun x => by
    have h2 : (IsometryEquiv.addRight b : UnitAddTorus d ≃ᵢ UnitAddTorus d) '' K = K := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact K.add_mem hz hb
      · intro hy
        exact ⟨y - b, K.sub_mem hy hb, by simp⟩
    have h3 := Metric.infDist_image (IsometryEquiv.addRight b : UnitAddTorus d ≃ᵢ UnitAddTorus d).isometry (x := x) (t := K)
    rw [h2] at h3
    exact h3
  have h2 := const_of_invariant ha f fun x => by
    change ((Metric.infDist (x + b) K : ℝ) : ℂ) = _
    rw [h1 x]; rfl
  have h3 : ∀ x, x ∈ K := fun x => by
    have h4 : ((Metric.infDist x K : ℝ) : ℂ) = ((Metric.infDist (0 : UnitAddTorus d) K : ℝ) : ℂ) := h2 x 0
    have h5 : Metric.infDist x (K : Set (UnitAddTorus d)) = 0 := by
      rw [Complex.ofReal_injective h4]; exact Metric.infDist_zero_of_mem K.zero_mem
    exact (hK.mem_iff_infDist_zero hne).2 h5
  intro x
  have h4 := h3 x
  have h5 : (range fun n : ℤ => n • b) = (AddSubgroup.zmultiples b : Set (UnitAddTorus d)) := rfl
  rw [h5, ← AddSubgroup.topologicalClosure_coe]
  exact h4

end Paper11
