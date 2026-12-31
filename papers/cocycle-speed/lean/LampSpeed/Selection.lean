import LampSpeed.WalkDefs
import LampSpeed.Transport
import Mathlib.Probability.Distributions.Uniform

/-! Section 4. A finite uniform class of digit perturbations preserves the
law of the walk. Averaging retains one starting point and one background. -/

open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace LampSpeed

variable {I X : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace X]

def uniform (I : Type) [MeasurableSpace I] [Fintype I] : Measure I :=
  Measure.uniformOfFinset univ

lemma uniform_atom (i : I) : uniform I {i} = (Fintype.card I : ℝ≥0∞)⁻¹ := by
  simp [uniform, Measure.uniformOfFinset_apply_singleton]

instance uniform_prob [Nonempty I] : IsProbabilityMeasure (uniform I) := by
  constructor
  have h : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  simp [uniform, Measure.uniformOfFinset_apply, ENNReal.div_self, h]

lemma uniform_pos (i : I) : uniform I {i} ≠ 0 := by
  rw [uniform_atom]
  simp

lemma uniform_permute (e : Equiv.Perm I) : MeasurePreserving e (uniform I) (uniform I) := by
  have hm : Measurable e := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton i), show e ⁻¹' {i} = {e.symm i} by
      ext x; exact e.eq_symm_apply.symm,
    uniform_atom, uniform_atom]

variable [Nonempty I] (μ : Measure X) [IsProbabilityMeasure μ]

def perturb (f : ℕ → Equiv.Perm I) (p : X × (ℕ → I)) : X × (ℕ → I) :=
  (p.1, fun i => f i (p.2 i))

lemma perturb_preserves (f : ℕ → Equiv.Perm I) :
    MeasurePreserving (perturb (X := X) f) (Walk.law μ (uniform I)) (Walk.law μ (uniform I)) := by
  have h : MeasurePreserving (fun w : ℕ → I => fun i => f i (w i)) (Walk.iid (uniform I))
      (Walk.iid (uniform I)) := by
    refine ⟨measurable_pi_iff.mpr (fun i =>
      (uniform_permute (f i)).measurable.comp (measurable_pi_apply i)), ?_⟩
    unfold Walk.iid
    rw [Measure.infinitePi_map_pi (fun _ => uniform I)
      (f := fun i => (f i : I → I)) (fun i => (uniform_permute (f i)).measurable)]
    simp only [(uniform_permute _).map_eq]
  exact (MeasurePreserving.id μ).prod h

theorem select_many {B : Type} [Fintype B] [Nonempty B] (f : B → ℕ → Equiv.Perm I)
    (s : Set (X × (ℕ → I))) (hs : MeasurableSet s)
    (h : 1/2 < Walk.law μ (uniform I) s) :
    ∃ p : X × (ℕ → I), ∃ F : Finset B, Fintype.card B < 2*F.card ∧
      ∀ a ∈ F, perturb (f a) p ∈ s := by
  classical
  let ν := Walk.law μ (uniform I)
  let g (a : B) (p : X × (ℕ → I)) := s.indicator (fun _ => (1:ℝ)) (perturb (f a) p)
  have hi : Integrable (s.indicator (fun _ => (1:ℝ))) ν := (integrable_const _).indicator hs
  have hgi (a : B) : Integrable (g a) ν :=
    (perturb_preserves μ (f a)).integrable_comp_of_integrable hi
  have hg (a : B) : (∫ p, g a p ∂ν) = ν.real s :=
    (integral_preserved (perturb_preserves μ (f a)) hi).trans (integral_indicator_one hs)
  have hreal : (1:ℝ)/2 < ν.real s := by
    have ht := ENNReal.toReal_strict_mono (measure_ne_top _ _) h
    simpa [measureReal_def, ν] using ht
  let choose (p : X × (ℕ → I)) := univ.filter fun a => perturb (f a) p ∈ s
  by_contra! nope
  have bound (p : X × (ℕ → I)) : (∑ a, g a p) ≤ (Fintype.card B:ℝ) / 2 := by
    have hn : 2*(choose p).card ≤ Fintype.card B := by
      by_contra! he
      obtain ⟨a,ha,hbad⟩ := nope p (choose p) he
      exact hbad (mem_filter.mp ha).2
    have eq : ∑ a, g a p = ((choose p).card:ℝ) := by
      simp only [g, Set.indicator, choose, sum_boole]
    rw [eq, le_div_iff₀ (by norm_num : (0:ℝ)<2), mul_comm]
    exact_mod_cast hn
  have ha := integral_mono (integrable_finsetSum _ (fun a _ => hgi a))
    (integrable_const _) bound
  rw [integral_finsetSum _ (fun a _ => hgi a)] at ha
  simp only [hg, sum_const, card_univ, nsmul_eq_mul, integral_const, probReal_univ,
    one_smul] at ha
  nlinarith [show (0:ℝ) < Fintype.card B by positivity]

end LampSpeed
