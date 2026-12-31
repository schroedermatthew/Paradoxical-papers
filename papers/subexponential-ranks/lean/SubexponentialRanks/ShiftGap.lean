import SubexponentialRanks.Weights
import SubexponentialRanks.Gap

/-! # §6.2. Lemma 8 on the free Bernoulli shift -/

open Set MeasureTheory Filter Paper10
open scoped Classical ENNReal symmDiff unitInterval
noncomputable section
namespace SubexponentialRanks.Shift

abbrev U := Γ → I
abbrev V := FreePart Γ
abbrev μ := freeMeasure Γ
abbrev ν := product Γ

def generator (i : Bool) : Γ := FreeGroup.of i

def T (i : Bool) : V ≃ V := MulAction.toPerm (generator i)

theorem mp (g : Γ) : MeasurePreserving (fun x : V => g • x) μ μ :=
  measurePreserving_smul_free measurable_translate measurePreserving_translate product_free _

theorem pres (i) : MeasurePreserving (T i) μ μ := mp _

def diff (A : Set U) (s : Γ) := {x : U | s • x ∈ A} ∆ A

theorem md {A : Set U} (h : MeasurableSet A) (s) : MeasurableSet (diff A s) :=
  (h.preimage (measurable_translate s)).symmDiff h

theorem opposite {A : Set U} (h : MeasurableSet A) (s : Γ) :
    ν.real (diff A s⁻¹) = ν.real (diff A s) := by
  have eq : diff A s⁻¹ = translate s⁻¹ ⁻¹' diff A s := by
    ext x
    change x ∈ diff A s⁻¹ ↔ s⁻¹ • x ∈ diff A s
    simp only [diff,Set.mem_symmDiff,Set.mem_ofPred_eq,smul_inv_smul]
    tauto
  rw [eq]
  exact (measurePreserving_translate _).measureReal_preimage (md h s).nullMeasurableSet

theorem sym_bound {A : Set U} (h : MeasurableSet A) (s : Γ) (hs : s ∈ S) :
    ν.real (diff A s) ≤ max (ν.real (diff A (generator false))) (ν.real (diff A (generator true))) := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hs
  have l : ν.real (diff A (generator i)) ≤ max (ν.real (diff A (generator false)))
      (ν.real (diff A (generator true))) := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  cases b
  · exact (opposite h (generator i)).le.trans l
  · exact l

theorem energy {A : Set U} (h : MeasurableSet A) (s : Γ) :
    let f (x) := A.indicator (1 : U → ℝ) x - ν.real A
    ν.real (diff A s) = 2 * (ν.real A * ν.real Aᶜ) - 2 * ∫ x, f (s • x) * f x ∂ν := by
  intro f
  have hf : MemLp f 2 ν :=
    (memLp_indicator_const 2 h.nullMeasurableSet 1 (.inr (measure_ne_top ν A))).sub (memLp_const _)
  have ms : MeasurePreserving (fun x : U => s • x) ν ν := measurePreserving_translate _
  have i : ∫ x, f x ^ 2 ∂ν = ν.real A * ν.real Aᶜ := (integral_indicator_sub h).2
  have a : ∫ x, f (s • x) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν :=
    ms.integral_comp (MeasurableEquiv.measurableEmbedding
      (show U ≃ᵐ U from ⟨MulAction.toPerm s,ms.measurable,measurable_translate s⁻¹⟩))
      (fun x => f x ^ 2)
  have b (x : U) : (diff A s).indicator (1 : U → ℝ) x =
      (f (s • x)^2 + f x^2) - 2 * (f (s • x)*f x) := by
    by_cases e : x ∈ A <;> by_cases l : s • x ∈ A <;>
      simp [diff,Set.mem_symmDiff,f,e,l] <;> ring
  have q : MemLp (fun x => f (s • x)) 2 ν := hf.comp_measurePreserving ms
  have plus : Integrable (fun x => f (s • x)^2 + f x^2) ν := q.integrable_sq.add hf.integrable_sq
  have minus : Integrable (fun x => 2*(f (s • x)*f x)) ν := (q.integrable_mul hf).const_mul _
  rw [← integral_indicator_one (md h s),integral_congr_ae (Eventually.of_forall b),
    integral_sub plus minus,
    integral_add q.integrable_sq hf.integrable_sq,integral_const_mul,a,i]
  ring

theorem full_gap {A : Set U} (h : MeasurableSet A) :
    (2-Real.sqrt 3) * ν.real A * (1-ν.real A) ≤
      max (ν.real (diff A (generator false))) (ν.real (diff A (generator true))) := by
  let f (x) := A.indicator (1 : U → ℝ) x - ν.real A
  have hf : MemLp f 2 ν :=
    (memLp_indicator_const 2 h.nullMeasurableSet 1 (.inr (measure_ne_top ν A))).sub (memLp_const _)
  have i : ∫ x, f x ^ 2 ∂ν = ν.real A * ν.real Aᶜ := (integral_indicator_sub h).2
  have b := bernoulli_estimate (by positivity) sharp f hf (integral_indicator_sub h).1
  rw [i] at b
  have t := Finset.sum_le_sum (s := S) (fun s a => (energy h s).symm.le.trans
    (sym_bound h s a))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,← Finset.mul_sum,
    four,nsmul_eq_mul,nsmul_eq_mul] at t
  rw [probReal_compl_eq_one_sub h] at b t
  push_cast at t
  unfold f at b
  linarith

theorem lemma8 : Gap μ (fun i => T i) := by
  intro A h
  let B : Set U := Subtype.val '' A
  have m : MeasurableSet B := (MeasurableEmbedding.subtypeVal
    (measurableSet_freePoints measurable_translate)).measurableSet_image.mpr h
  have sub : MeasurePreserving (Subtype.val : V → U) μ ν :=
    measurePreserving_coe measurable_translate product_free
  have pre : Subtype.val ⁻¹' B = A := Subtype.val_injective.preimage_image A
  have q (s) : ν.real (diff B (generator s)) = μ.real ((T s ⁻¹' A) ∆ A) := by
    rw [← sub.measureReal_preimage (md m _).nullMeasurableSet]
    have e : Subtype.val ⁻¹' diff B (generator s) = (T s ⁻¹' A) ∆ A := by
      ext x
      have a (y : V) : y.val ∈ B ↔ y ∈ A := by
        change y ∈ Subtype.val ⁻¹' B ↔ _
        rw [pre]
      simp only [mem_preimage,diff,Set.mem_symmDiff,Set.mem_ofPred_eq,
        show generator s • x.val = (T s x).val from rfl,a]
    rw [e]
  have z := full_gap m
  rw [q,q,← sub.measureReal_preimage m.nullMeasurableSet,pre] at z
  exact z

#print axioms lemma8

end SubexponentialRanks.Shift
