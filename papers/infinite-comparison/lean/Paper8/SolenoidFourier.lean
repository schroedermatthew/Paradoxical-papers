import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! §10.4. The finite torus density criterion. Distance to the cyclic
subgroup is invariant. Translation invariance kills all its nonconstant
Fourier coefficients, so its Fourier series reduces to a constant. -/

open MeasureTheory UnitAddTorus Metric
noncomputable section
namespace Paper8.Solenoid

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

lemma character (n : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,AddCircle.fourier_apply,
    zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

lemma invariant_constant (a : UnitAddTorus ι)
    (ha : ∀ n : ι → ℤ, n ≠ 0 → mFourier n a ≠ 1)
    (f : C(UnitAddTorus ι, ℂ)) (h : ∀ x, f (a+x) = f x) (x : UnitAddTorus ι) :
    f x = mFourierCoeff f 0 := by
  classical
  have van (n : ι → ℤ) (hn : n ≠ 0) : mFourierCoeff f n = 0 := by
    have he : mFourier (-n) a * mFourierCoeff f n = mFourierCoeff f n := by
      unfold mFourierCoeff
      rw [← integral_const_mul,← integral_add_left_eq_self (μ := volume)
        (fun t => mFourier (-n) t • f t) a]
      simp only [character,h,smul_eq_mul,mul_assoc]
    by_contra bad
    exact ha _ (neg_ne_zero.mpr hn) ((mul_eq_right₀ bad).mp he)
  have hs := (hasSum_single 0 van).summable
  have ser := hasSum_mFourier_series_apply_of_summable (f := f) hs x
  have single := hasSum_single (f := fun i => mFourierCoeff f i • mFourier i x) 0
    (fun i hi => by rw [van _ hi,zero_smul])
  simpa only [mFourier_zero,one_apply,smul_eq_mul,mul_one] using ser.unique single

theorem torus_dense (a : UnitAddTorus ι)
    (ha : ∀ n : ι → ℤ, n ≠ 0 → mFourier n a ≠ 1) :
    DenseRange (fun n : ℤ => n • a) := by
  let K := AddSubgroup.zmultiples a
  have mem : a ∈ K := AddSubgroup.mem_zmultiples _
  have eq : (fun x => a + x) '' (K : Set _) = (K : Set _) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact K.add_mem mem hy
    · exact fun h => ⟨-a+x,K.add_mem (K.neg_mem mem) h,add_neg_cancel_left _ _⟩
  let f : C(UnitAddTorus ι, ℂ) := ⟨fun x => infDist x K,
    Complex.continuous_ofReal.comp (continuous_infDist_pt _)⟩
  have inv (x) : f (a+x) = f x := by
    have e := infDist_image (x := x) (t := (K : Set _)) (isometry_add_left a)
    rw [eq] at e
    exact congrArg Complex.ofReal e
  intro x
  rw [← AddSubgroup.coe_zmultiples,mem_closure_iff_infDist_zero ⟨0,K.zero_mem⟩]
  have h := (invariant_constant a ha f inv x).trans (invariant_constant a ha f inv 0).symm
  exact (Complex.ofReal_injective h).trans (infDist_zero_of_mem K.zero_mem)

end Paper8.Solenoid
