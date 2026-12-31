import LampSpeed.PhaseBernoulli
import LampSpeed.PhaseCode
import Mathlib.Dynamics.Ergodic.Action.Basic

/-! §5. Product of the finite orbit with the fair Bernoulli action. -/

open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace LampSpeed.Phase

abbrev Space (k b : ℕ) := Orbit k b × (Lamp k → Bool)
variable {k b : ℕ}

instance : MulAction (Lamp k) (Space k b) where
  smul g := Prod.map (rot g) (shift g)
  one_smul _ := Prod.ext (rot_one _) (shift_one _)
  mul_smul g h _ := Prod.ext (rot_mul g h _) (shift_mul g h _)

@[simp] lemma first_smul (g : Lamp k) (x : Space k b) : (g • x).1 = rot g x.1 := rfl
@[simp] lemma second_smul (g : Lamp k) (x : Space k b) : (g • x).2 = shift g x.2 := rfl

variable [NeZero b]

def law (k b : ℕ) [NeZero b] : Measure (Space k b) :=
  (uniformOn univ).prod (coins (Lamp k))

instance : IsProbabilityMeasure (law k b) := by unfold law; infer_instance

theorem rot_preserves (g : Lamp k) :
    MeasurePreserving (rot g : Orbit k b → Orbit k b) (uniformOn univ) (uniformOn univ) := by
  have hl : Function.LeftInverse (rot g⁻¹) (rot g : Orbit k b → Orbit k b) :=
    fun p => by simp [← rot_mul]
  have hr : Function.RightInverse (rot g⁻¹) (rot g : Orbit k b → Orbit k b) :=
    fun p => by simp [← rot_mul]
  have hb := And.intro hl.injective hr.surjective
  have h : Measurable (rot g : Orbit k b → Orbit k b) := measurable_of_finite _
  let _ := Fintype.ofFinite (Orbit k b)
  refine ⟨h, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h hA, uniformOn_univ, uniformOn_univ, Measure.count_apply (h hA),
    Measure.count_apply hA, Set.encard_preimage_of_bijective hb]

theorem preserves (g : Lamp k) :
    MeasurePreserving (fun x : Space k b => g • x) (law k b) (law k b) :=
  (rot_preserves g).prod (shift_preserves g)

instance : MeasurableConstSMul (Lamp k) (Space k b) :=
  ⟨fun g => (preserves g).measurable⟩

theorem free (g : Lamp k) (h : g ≠ 1) :
    law k b {x : Space k b | g • x = x} = 0 := by
  have hi := (fixed_null g h)
  have hmeas := measurableSet_eq_fun (shift_preserves g).measurable measurable_id
  have hpre : law k b (Prod.snd ⁻¹' {x | shift g x = x}) = 0 :=
    (measurePreserving_snd.measure_preimage hmeas.nullMeasurableSet).trans hi
  exact measure_mono_null (fun x hx => congrArg Prod.snd hx) hpre

theorem essentially_free :
    ∀ᵐ x ∂law k b, ∀ g : Lamp k, g • x = x → g = 1 := by
  apply ae_all_iff.mpr
  intro g
  by_cases hg : g = 1
  · exact .of_forall fun _ _ => hg
  · exact (measure_eq_zero_iff_ae_notMem.mp (free g hg)).mono fun _ hn h => (hn h).elim

private theorem measure_sections {A : Set (Space k b)} (hA : MeasurableSet A)
    (hi : ∀ g : Lamp k, (fun x : Space k b => g • x) ⁻¹' A = A) :
    law k b A = 0 ∨ law k b Aᶜ = 0 := by
  let ν := coins (Lamp k)
  let p := base k b
  let S (q : Orbit k b) := Prod.mk q ⁻¹' A
  have hm (q : Orbit k b) : MeasurableSet (S q) :=
    hA.preimage (measurable_const.prodMk measurable_id)
  have he (g : Lamp k) : shift g ⁻¹' S (rot g p) = S p := by
    ext x
    exact Set.ext_iff.mp (hi g) (p, x)
  have heq (q : Orbit k b) : ν (S q) = ν (S p) := by
    obtain ⟨g, rfl⟩ := rot_transitive p q
    exact ((shift_preserves g).measure_preimage
      (hm _).nullMeasurableSet).symm.trans (congrArg ν (he g))
  have hinf : {g | shift g ⁻¹' S p = S p}.Infinite := by
    have ht : tau k ≠ 1 := fun h => by
      have heq := congrArg Lamp.height h
      simp [tau] at heq
    have inj : Function.Injective fun n : ℕ => (tau k)^(b*n) :=
      (powers_injective ht).comp (mul_right_injective₀ (NeZero.ne b))
    refine (infinite_range_of_injective inj).mono ?_
    rintro _ ⟨n,rfl⟩
    simpa only [mem_ofPred_eq, rot_tau_pow] using he (tau k ^ (b*n))
  rcases zero_one (hm p) hinf with hz|hz
  · left
    have hall (q : Orbit k b) : ν (Prod.mk q ⁻¹' A) = 0 := (heq q).trans hz
    rw [law, Measure.prod_apply hA]
    simp only [show coins (Lamp k) = ν from rfl, hall, lintegral_zero]
  · right
    have hall (q : Orbit k b) : ν (Prod.mk q ⁻¹' Aᶜ) = 0 := by
      exact (prob_compl_eq_zero_iff (hm q)).mpr
        ((heq q).trans ((prob_compl_eq_zero_iff (hm p)).mp hz))
    rw [law, Measure.prod_apply hA.compl]
    simp only [show coins (Lamp k) = ν from rfl, hall, lintegral_zero]

instance : SMulInvariantMeasure (Lamp k) (Space k b) (law k b) :=
  ⟨fun g _ hs => (preserves g).measure_preimage hs.nullMeasurableSet⟩

theorem ergodic : ErgodicSMul (Lamp k) (Space k b) (law k b) := by
  refine ⟨?_⟩
  intro A hA hi
  let S := ⋂ g : Lamp k, (fun x : Space k b => g • x) ⁻¹' A
  have hm : MeasurableSet S := MeasurableSet.iInter fun g => hA.preimage (preserves g).measurable
  have he : S =ᵐ[law k b] A := by
    filter_upwards [ae_all_iff.mpr hi] with x hx
    exact ⟨fun h => (hx 1).mp (mem_iInter.mp h 1), fun h => mem_iInter.mpr fun g => (hx g).mpr h⟩
  have hinv (g : Lamp k) : (fun x : Space k b => g • x) ⁻¹' S = S := by
    ext x
    simp only [S, mem_preimage, mem_iInter]
    constructor
    · intro h a
      simpa [smul_smul] using h (a*g⁻¹)
    · intro h a
      exact (smul_smul a g x).symm ▸ h (a*g)
  apply Filter.EventuallyEmptyOrUniv.congr _ he
  rw [eventuallyEmptyOrUniv_iff]
  rcases measure_sections hm hinv with h|h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h)
  · exact Or.inl (ae_iff.mpr h)

end LampSpeed.Phase
