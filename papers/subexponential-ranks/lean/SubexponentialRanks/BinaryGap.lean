import SubexponentialRanks.ShiftGap

/-! # §6.2. The exact set inequality for the fair two-symbol shift -/

open Set MeasureTheory Filter Paper10
open scoped Classical ENNReal symmDiff unitInterval
noncomputable section
namespace SubexponentialRanks.Shift

namespace Binary
def half : I := ⟨1/2,by norm_num⟩
def bit (u : I) : Bool := decide (u < half)

theorem test : Measurable bit := by
  apply measurable_to_countable'
  intro b
  cases b
  · have h : bit ⁻¹' {false} = (Iio half)ᶜ := by ext; simp [bit]
    rw [h]
    exact measurableSet_Iio.compl
  have h : bit ⁻¹' {true} = Iio half := by ext; simp [bit]
  rw [h]
  exact measurableSet_Iio

def coin := (volume : Measure I).map bit

instance : IsProbabilityMeasure coin :=
  (Measure.isProbabilityMeasure_map_iff test.aemeasurable).mpr inferInstance

theorem fair (b : Bool) : coin.real {b} = 1/2 := by
  have h : bit ⁻¹' {true} = Iio half := by ext; simp [bit]
  have q : coin.real {true} = 1/2 := by
    rw [measureReal_def,coin,Measure.map_apply test (measurableSet_singleton true),h,
      unitInterval.volume_Iio]
    change (ENNReal.ofReal (1/2)).toReal = _
    rw [ENNReal.toReal_ofReal (by norm_num)]
  cases b
  · rw [show ({false} : Set Bool) = {true}ᶜ by ext x; cases x <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton _),q]
    norm_num
  exact q

abbrev Ω := Γ → Bool
def law := Measure.infinitePi fun _ : Γ => coin
def read (x : U) (a : Γ) := bit (x a⁻¹)

theorem projection : MeasurePreserving read ν law := by
  let e := Equiv.inv Γ
  let w (x : U) (g : Γ) := bit (x g)
  have m : Measurable w := Measurable.of_eval fun g => test.comp (measurable_pi_apply g)
  have q : MeasurePreserving w ν law := ⟨m,Measure.infinitePi_map_pi
    (fun _ : Γ => (volume : Measure I)) (f := fun _ => bit) (fun _ => test)⟩
  let f := Equiv.piCongrLeft (fun _ : Γ => Bool) e
  have eq (x : Ω) (g : Γ) : f x g = x (e.symm g) := by
    obtain ⟨h,rfl⟩ := e.surjective g
    simp [f,Equiv.piCongrLeft_apply_apply]
  have p : MeasurePreserving f law law := by
    refine ⟨?_,Measure.infinitePi_map_piCongrLeft (fun _ : Γ => coin) e⟩
    apply Measurable.of_eval
    intro g
    simp_rw [eq]
    exact measurable_pi_apply _
  have t : read = f ∘ w := by
    funext x g
    rw [Function.comp_apply,eq]
    rfl
  rw [t]
  exact p.comp q

def shift (s : Γ) (x : Ω) : Ω := fun g => x (s⁻¹*g)

theorem comm (s : Γ) (x : U) : read (s • x) = shift s (read x) := by
  funext g
  change bit (x (g⁻¹*s)) = bit (x ((s⁻¹*g)⁻¹))
  rw [mul_inv_rev,inv_inv]

theorem lemma8 (A : Set Ω) (m : MeasurableSet A) :
    (2-Real.sqrt 3)*law.real A*(1-law.real A) ≤
    max (law.real ((shift (generator false) ⁻¹' A) ∆ A))
      (law.real ((shift (generator true) ⁻¹' A) ∆ A)) := by
  have eq (s : Γ) : ν.real (diff (read ⁻¹' A) s) = law.real ((shift s ⁻¹' A) ∆ A) := by
    have ms : Measurable (shift s) := Measurable.of_eval fun g => measurable_pi_apply _
    rw [← projection.measureReal_preimage ((m.preimage ms).symmDiff m).nullMeasurableSet]
    congr 1
    ext x
    simp only [diff,Set.mem_symmDiff,mem_ofPred_eq,mem_preimage,comm]
  have q := full_gap (m.preimage projection.measurable)
  rw [eq,eq,projection.measureReal_preimage m.nullMeasurableSet] at q
  exact q

#print axioms lemma8
end Binary
end SubexponentialRanks.Shift
