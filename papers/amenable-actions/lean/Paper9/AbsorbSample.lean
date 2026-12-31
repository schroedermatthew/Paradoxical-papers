import Paper9.AbsorbInvariant
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.UniformOn

/-! §§6.1 and 7.3. Weak limits of the uniform measures on finite
tower classes are invariant under the full AF relation. -/

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] {R : X → X → Prop}

def fiber (R : X → X → Prop) (x : X) := {y | R x y}

lemma fin (t : AFTower R) (x : X) : (fiber R x).Finite := by
  obtain ⟨_,h⟩ := class_bound t
  exact (h x).1

lemma positive (t : AFTower R) (x : X) : 0 < (fiber R x).ncard :=
  (ncard_pos (fin t x)).mpr ⟨x,t.equiv.refl x⟩

variable [MeasurableSpace X] [BorelSpace X]

def sample (t : AFTower R) (x : X) : ProbabilityMeasure X :=
  ⟨uniformOn (fiber R x),isProbabilityMeasure_uniformOn (fin t x) ⟨x,t.equiv.refl x⟩⟩

lemma sample_apply (t : AFTower R) (x : X) (B : Set X) :
    (sample t x : Measure X) B =
      ((fiber R x ∩ B).ncard : ENNReal) / (fiber R x).ncard := by
  have f := fin t x
  change uniformOn _ _ = _
  rw [uniformOn,cond_apply f.measurableSet,Measure.count_apply_finite _ f,
    Measure.count_apply_finite _ (f.inter_of_left _),← ncard_eq_toFinset_card _ f,
    ← ncard_eq_toFinset_card _ (f.inter_of_left _),ENNReal.div_eq_inv_mul]

lemma sample_map (t : AFTower R) (x : X) (h : X ≃ₜ X) (m : ∀ z, R z (h z)) :
    (sample t x).map h = sample t x := by
  apply Subtype.ext
  change Measure.map h (sample t x : Measure X) = (sample t x : Measure X)
  ext B hb
  have e : BijOn h (fiber R x ∩ h ⁻¹' B) (fiber R x ∩ B) := by
    refine ⟨fun y hy => ⟨t.equiv.trans hy.1 (m y),hy.2⟩,h.injective.injOn,?_⟩
    intro z hz
    refine ⟨h.symm z,⟨?_,show h (h.symm z) ∈ B by rw [h.apply_symm_apply]; exact hz.2⟩,
      h.apply_symm_apply z⟩
    have hz' := m (h.symm z)
    rw [h.apply_symm_apply] at hz'
    exact t.equiv.trans hz.1 (t.equiv.symm hz')
  rw [Measure.map_apply h.continuous.measurable hb,sample_apply,sample_apply,e.ncard_eq]

lemma limit_invariant [Nonempty X] (A : Exhaustion R) (hr : Equivalence R)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (x : ℕ → X)
    {μ : ProbabilityMeasure X}
    (lim : Tendsto (fun n => sample (A.tower (m n)) (x n)) atTop (𝓝 μ)) :
    Invariant R (μ : Measure X) := by
  obtain ⟨F,cnt,mov,cover⟩ := countable_charts A
  apply invariant_charts hr cnt cover
  intro h hh
  obtain ⟨k,hk⟩ := mov h hh
  have cl := isClosed_eq (ProbabilityMeasure.continuous_map h.continuous) continuous_id
  have eq : μ.map h = μ := by
    apply cl.mem_of_tendsto lim
    filter_upwards [hm.eventually (eventually_ge_atTop k)] with n hn
    exact sample_map _ _ _ (fun z => A.mono hn (hk z))
  exact congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) eq

end Paper9.Absorb
