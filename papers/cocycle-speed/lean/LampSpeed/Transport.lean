import LampSpeed.Source
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Sections 1 and 3. Work on the invariant conull domain of the cocycle.
Only integrability at the finite system of generators will be used. -/

open MeasureTheory Filter
open LampSpeed.Strip
noncomputable section
namespace LampSpeed

instance {M : Type} : MeasurableSpace (Wreath M) := ⊤
instance {M : Type} : DiscreteMeasurableSpace (Wreath M) := ⟨fun _ => trivial⟩

variable {G X N : Type} [Group G] [MeasurableSpace X] [MulAction G X]
  [AddCommGroup N] [Module R N] {μ : Measure X}

/-- The labels count group moves, including those in the stabilizer. -/
structure Transport (G N : Type) [Group G] [MulAction G X] [AddCommGroup N] [Module R N]
    (μ : Measure X) where
  pmp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ
  erg : ∀ s : Set X, MeasurableSet s →
    (∀ g : G, (fun x : X => g • x) ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0
  C : G → X → Wreath N
  meas : ∀ g, Measurable (C g)
  law : ∀ g h x, C (g*h) x = C g (h • x) * C h x
  label : X → ℕ
  ml : Measurable label
  finite : ∀ᵐ x ∂μ, {g | C g x = 1 ∧ label (g • x) = label x}.Finite

/-- The four elementary properties of the word norm needed for the moment estimates. -/
structure NormData (N : Type) [AddCommGroup N] [Module R N] where
  len : Wreath N → ℕ
  zero : len 1 = 0
  inv : ∀ g, len g⁻¹ = len g
  mul : ∀ g h, len (g*h) ≤ len g + len h
  ht : ∀ g, g.ht.natAbs ≤ len g

lemma integral_preserved {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {f : X → Y} (hf : MeasurePreserving f μ ν) {g : Y → ℝ}
    (hg : Integrable g ν) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have e : AEStronglyMeasurable g (Measure.map f μ) := by rw [hf.map_eq]; exact hg.1
  rw [← integral_map hf.measurable.aemeasurable e, hf.map_eq]

namespace Transport

variable (t : Transport G N μ) (w : NormData N)

lemma identity (x : X) : t.C 1 x = 1 := by
  have h := t.law 1 1 x
  rw [one_mul, one_smul] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

lemma inverse (g : G) (x : X) : t.C g⁻¹ x = (t.C g (g⁻¹ • x))⁻¹ := by
  have h := t.law g g⁻¹ x
  rw [mul_inv_cancel, t.identity] at h
  exact eq_inv_of_mul_eq_one_right h.symm

def cost (g : G) (x : X) : ℝ := w.len (t.C g x)
def height (g : G) (x : X) : ℝ := (t.C g x).ht
def mean (g : G) : ℝ := ∫ x, t.height g x ∂μ
def expense (g : G) : ℝ := ∫ x, t.cost w g x ∂μ

lemma nonneg (g : G) (x : X) : 0 ≤ t.cost w g x := Nat.cast_nonneg _
lemma expense_nn (g : G) : 0 ≤ t.expense w g := integral_nonneg (t.nonneg w g)
lemma cost_meas (g : G) : Measurable (t.cost w g) :=
  (measurable_from_top (f := fun p : Wreath N => (w.len p : ℝ))).comp (t.meas g)
lemma height_meas (g : G) : Measurable (t.height g) :=
  (measurable_from_top (f := fun p : Wreath N => (p.ht : ℝ))).comp (t.meas g)

lemma cost_mul (g h : G) (x : X) :
    t.cost w (g*h) x ≤ t.cost w g (h • x) + t.cost w h x := by
  unfold cost
  rw [t.law]
  exact_mod_cast w.mul _ _

lemma cost_inv (g : G) (x : X) : t.cost w g⁻¹ x = t.cost w g (g⁻¹ • x) := by
  simp only [cost, inverse, w.inv]

def Moment : Prop := ∀ g, Integrable (t.cost w g) μ

lemma integrable_height (hm : t.Moment w) (g : G) : Integrable (t.height g) μ := by
  apply (hm g).mono' (t.height_meas g).aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [Real.norm_eq_abs, height, cost, ← Int.cast_abs]
  exact_mod_cast (show |(t.C g x).ht| ≤ (w.len (t.C g x) : ℤ) from by
    have := w.ht (t.C g x)
    rw [← Int.natCast_natAbs]
    exact_mod_cast this)

lemma mean_mul (hm : t.Moment w) (g h : G) : t.mean (g*h) = t.mean g + t.mean h := by
  have he : t.height (g*h) = fun x => t.height g (h • x) + t.height h x := by
    ext x
    simp only [height, t.law, Wreath.mul_ht, Int.cast_add]
  have hg := t.integrable_height w hm g
  unfold mean
  rw [he]
  exact (integral_add ((t.pmp h).integrable_comp_of_integrable hg)
    (t.integrable_height w hm h)).trans (congrArg (· + _) (integral_preserved (t.pmp h) hg))

lemma expense_mul (hm : t.Moment w) (g h : G) :
    t.expense w (g*h) ≤ t.expense w g + t.expense w h := by
  have hg := (t.pmp h).integrable_comp_of_integrable (hm g)
  refine (integral_mono (hm (g*h)) (hg.add (hm h)) (t.cost_mul w g h)).trans_eq ?_
  unfold expense
  exact (integral_add hg (hm h)).trans (congrArg (· + _) (integral_preserved (t.pmp h) (hm g)))

lemma expense_inv (hm : t.Moment w) (g : G) : t.expense w g⁻¹ = t.expense w g := by
  unfold expense
  simp only [cost_inv]
  exact integral_preserved (t.pmp _) (hm g)

end Transport

open Wreath

theorem moment_of_generators {M : Type} [AddCommGroup M] [Module R M] [MulAction (Wreath M) X]
    (t : Transport (Wreath M) N μ) (w : NormData N) {r : ℕ} (z : Fin r → M)
    (hz : Submodule.span R (Set.range z) = ⊤)
    (ht : Integrable (t.cost w tau) μ) (hl : ∀ j, Integrable (t.cost w (put (z j))) μ) :
    t.Moment w := by
  refine generate z hz (fun g => Integrable (t.cost w g) μ) ?_ ?_ ?_ ht hl
  · have h : t.cost w 1 = fun _ => 0 := by ext; simp [Transport.cost, t.identity, w.zero]
    rw [h]; exact integrable_zero _ _ _
  · intro a b ha hb
    apply (((t.pmp b).integrable_comp_of_integrable ha).add hb).mono'
      (t.cost_meas w _).aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (t.nonneg w _ _)]
    exact t.cost_mul w a b x
  · intro a ha
    simp only [show t.cost w a⁻¹ = t.cost w a ∘ (fun x => a⁻¹ • x) from funext (t.cost_inv w a)]
    exact (t.pmp _).integrable_comp_of_integrable ha

end LampSpeed
