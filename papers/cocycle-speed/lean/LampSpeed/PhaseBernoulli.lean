import LampSpeed.PhaseGroup
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi

/-! §5. The fair Bernoulli shift. A translate with disjoint coordinates
is independent on a cylinder. Approximation proves ergodicity under any
infinite subgroup. This also treats each nontrivial cyclic subgroup. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal symmDiff
noncomputable section
namespace LampSpeed.Phase

def coins (G : Type) : Measure (G → Bool) :=
  Measure.infinitePi (fun _ => uniformOn (univ : Set Bool))

instance (G : Type) : IsProbabilityMeasure (coins G) := by unfold coins; infer_instance

variable {G : Type} [Group G]

def shift (g : G) (x : G → Bool) (i : G) := x (i*g)

@[simp] lemma shift_one (x : G → Bool) : shift 1 x = x := by
  ext i
  simp [shift]

lemma shift_mul (g h : G) (x : G → Bool) : shift (g*h) x = shift g (shift h x) := by
  ext i
  simp [shift, mul_assoc]

lemma shift_preserves (g : G) : MeasurePreserving (shift g) (coins G) (coins G) :=
  ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i => i*g) (mul_left_injective g)⟩

lemma separate_coords (S : Finset G) (A : Set (S → Bool)) (hA : MeasurableSet A)
    (g : G) (h : ∀ i ∈ S, ∀ j ∈ S, i * g ≠ j) :
    coins G (cylinder S A ∩ shift g ⁻¹' cylinder S A) = coins G (cylinder S A) ^ 2 := by
  classical
  let T := S.image (fun i => i*g)
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun j hj ht => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp ht
    exact h i hi j hj e
  let R (y : T → Bool) (i : S) := y ⟨i.val * g, Finset.mem_image.mpr ⟨_, i.property, rfl⟩⟩
  have hR : Measurable R := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hyp : iIndepFun (fun i (x : G → Bool) => x i) (coins G) :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  have ind := hyp.indepFun_finset S T hd (fun i => measurable_pi_apply i)
  rw [pow_two]
  refine (ind.measure_inter_preimage_eq_mul A (R ⁻¹' A) hA (hR hA)).trans ?_
  change coins G (cylinder S A) * coins G (shift g ⁻¹' cylinder S A) = _
  rw [(shift_preserves g).measure_preimage (hA.cylinder S).nullMeasurableSet]

private lemma close_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s t : Set Ω} (f : Ω → Ω) (hf : MeasurePreserving f μ μ)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hi : f ⁻¹' s = s)
    (htf : μ (t ∩ f ⁻¹' t) = μ t ^ 2) :
    μ.real s - μ.real s ^ 2 ≤ 4 * μ.real (t ∆ s) := by
  have hts : μ.real t - μ.real s ≤ μ.real (t ∆ s) := by
    have h := MeasuredSets.real_sub_real_le_dist (μ := μ) ⟨t,ht⟩ ⟨s,hs⟩
    exact h.trans_eq (MeasuredSets.dist_def (μ := μ) ⟨t,ht⟩ ⟨s,hs⟩)
  have hsub : s ⊆ (t ∩ f ⁻¹' t) ∪ ((t ∆ s) ∪ (f ⁻¹' (t ∆ s))) := by
    rw [preimage_symmDiff, hi, symmDiff_def, symmDiff_def]
    grind
  have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have h2 := measureReal_union_le (μ := μ) (t ∆ s) (f ⁻¹' (t ∆ s))
  rw [hf.measureReal_preimage (ht.symmDiff hs).nullMeasurableSet] at h2
  have h3 : μ.real (t ∩ f ⁻¹' t) = μ.real t ^ 2 := by
    rw [measureReal_def, htf, ENNReal.toReal_pow]; rfl
  have h4 : μ.real t + μ.real s ≤ 2 :=
    by linarith [show μ.real t ≤ 1 from measureReal_le_one,
      show μ.real s ≤ 1 from measureReal_le_one]
  have h5 := mul_le_mul_of_nonneg_right hts (add_nonneg
    (show 0 ≤ μ.real t from measureReal_nonneg) (show 0 ≤ μ.real s from measureReal_nonneg))
  have h6 := mul_le_mul_of_nonneg_left h4
    (show 0 ≤ μ.real (t ∆ s) from measureReal_nonneg)
  linarith only [h1,h2,h3,h5,h6]

/-- An event invariant under infinitely many translations has probability zero or one. -/
theorem zero_one {s : Set (G → Bool)} (hs : MeasurableSet s)
    (hi : {g | shift g ⁻¹' s = s}.Infinite) :
    coins G s = 0 ∨ coins G sᶜ = 0 := by
  classical
  let μ := coins G
  have hmain : μ.real s - μ.real s ^ 2 ≤ 0 := by
    by_contra! h
    let ε := (μ.real s - μ.real s ^ 2) / 4
    have he : 0 < ε := div_pos h (by norm_num)
    have hr : IsSetRing (measurableCylinders (fun _ : G => Bool)) := isSetRing_measurableCylinders
    obtain ⟨t, ht, hclose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ) hr ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
        (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hs (ENNReal.ofReal_pos.mpr he)
    have hclose' : μ.real (t ∆ s) < ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hclose
    obtain ⟨S, A, mA, rfl⟩ := (mem_measurableCylinders _).mp ht
    have hexcl := Set.finite_range (fun ij : S × S => ij.1.val⁻¹ * ij.2.val)
    obtain ⟨g,hg,hn⟩ := hi.exists_notMem_finite hexcl
    have sep : ∀ i ∈ S, ∀ j ∈ S, i*g ≠ j := by
      intro i hi j hj e
      exact hn ⟨(⟨i,hi⟩,⟨j,hj⟩), by change i⁻¹ * j = g; rw [← e, inv_mul_cancel_left]⟩
    have hb := close_bound μ (shift g) (shift_preserves g) hs (mA.cylinder S)
      hg (separate_coords S A mA g sep)
    unfold ε at hclose'
    linarith
  by_cases hz : μ s = 0
  · exact Or.inl hz
  right
  have hp : 0 < μ.real s :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz))
  apply (measureReal_eq_zero_iff (μ := μ) (s := sᶜ)).mp
  rw [measureReal_compl hs, probReal_univ]
  have hle : μ.real s ≤ 1 := measureReal_le_one
  by_contra h
  have hlt : μ.real s < 1 := lt_of_le_of_ne hle (fun e => h (by rw [e, sub_self]))
  nlinarith [mul_pos hp (sub_pos.mpr hlt)]

/-- For a nonidentity element the fixed-point set is invariant under its
infinite cyclic subgroup. A prescribed mismatch rules out full measure. -/
theorem fixed_null {k : ℕ} (g : Lamp k) (hg : g ≠ 1) :
    coins (Lamp k) {x | shift g x = x} = 0 := by
  let s := {x | shift g x = x}
  have hs : MeasurableSet s := measurableSet_eq_fun (shift_preserves g).measurable measurable_id
  have hinv (n : ℕ) : shift (g^n) ⁻¹' s = s := by
    ext x
    change shift g (shift (g^n) x) = shift (g^n) x ↔ shift g x = x
    rw [← shift_mul, ← pow_succ', pow_succ, shift_mul]
    exact (show Function.Injective (shift (g^n)) from by
      intro x y e
      have h := congrArg (shift (g^n)⁻¹) e
      simpa [← shift_mul] using h).eq_iff
  have hi : {a | shift a ⁻¹' s = s}.Infinite :=
    (infinite_range_of_injective (powers_injective hg)).mono (by rintro _ ⟨n,rfl⟩; exact hinv n)
  refine (zero_one hs hi).resolve_right ?_
  intro h
  let T := {x : Lamp k → Bool | x 1 = false} ∩ {x | x g = true}
  have hsub : T ⊆ sᶜ := by
    intro x hx he
    have hh : x (1*g) = x 1 := congrFun he 1
    rw [one_mul, hx.1, hx.2] at hh
    contradiction
  have ht := measure_mono_null hsub h
  have ind : iIndepFun (fun i (x : Lamp k → Bool) => x i) (coins (Lamp k)) :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  have e := (ind.indepFun (Ne.symm hg)).measure_inter_preimage_eq_mul
    {false} {true} (measurableSet_singleton _) (measurableSet_singleton _)
  have eval (i : Lamp k) (b : Bool) :
      coins (Lamp k) ((fun x => x i) ⁻¹' {b}) = (1:ℝ≥0∞) / 2 := by
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _), coins,
      Measure.infinitePi_map_eval, uniformOn_univ, Measure.count_singleton]
    simp
  change coins (Lamp k) T = _ at e
  rw [ht, eval, eval] at e
  norm_num at e

end LampSpeed.Phase
