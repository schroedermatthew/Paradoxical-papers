import LampSpeed.StepLaw
import LampSpeed.Walk

/-! §3, Lemma 3 as printed. The general path estimate is applied to the
heights H_j of the cocycle along the walk and to the lengths L_i of its steps. -/

open MeasureTheory Filter
open scoped ENNReal
open LampSpeed.Strip LampSpeed.Wreath LampSpeed.Walk
noncomputable section
namespace LampSpeed.Transport

variable {M N X I : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [MeasurableSpace X] [MulAction (Wreath M) X] {μ : Measure X}
    (t : Transport (Wreath M) N μ) (w : NormData N) {k r : ℕ}

lemma step_cost (g : I → Wreath M) (p : X × (ℕ → I)) (i : ℕ) :
    obs (fun a => t.cost w (g a)) ((skew (move g))^[i] p) =
      t.cost w (g (p.2 i)) (path g p.2 i • p.1) := by
  simp only [iterate_move, obs, Nat.add_zero]

/-- Lemma 3, formula (3). Here `output` at time j is C(p_j,x), and the second
bound concerns L_i = |C(g_i,x_i)| with x_i = p_i x. -/
theorem lemma3 [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] (hm : t.Moment w)
    (e : Fin k → M) (Z : I → M) (A : ℕ) (z : Fin r → M)
    (hz : Submodule.span R (Set.range z) = ⊤) (hZ : Full Z z)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    let _ : MeasurableSpace (I × Vec k A) := ⊤
    ∀ᶠ n : ℕ in atTop, Walk.law μ (uniform (I × Vec k A)) {p | ¬
      ((∀ j ≤ n, |((t.output (stepMap e Z A) p j).ht : ℝ) - j * t.drift Z| ≤ ε*n) ∧
        ∀ i < n, t.cost w (stepMap e Z A (p.2 i)) (path (stepMap e Z A) p.2 i • p.1) ≤ ε*n)}
      < δ := by
  intro _
  have : MeasurableSingletonClass (I × Vec k A) := ⟨fun _ => trivial⟩
  let g := stepMap e Z A
  obtain ⟨iy,hy⟩ := obs_integral (μ := μ) (f := fun i => t.height (g i))
    (fun _ => t.height_meas _) (fun _ => t.integrable_height w hm _)
  obtain ⟨il,_⟩ := obs_integral (μ := μ) (f := fun i => t.cost w (g i))
    (fun _ => t.cost_meas _ _) (fun _ => hm _)
  have h := Walk.lemma3 μ (uniform (I × Vec k A)) (move g) uniform_pos (fun _ => t.pmp _)
    (t.joint e Z A z hz hZ) _ _ iy il _ (hy.trans (t.average_height w hm e Z A)).symm ε hε δ hδ
  simpa only [t.sum_height, t.step_cost] using h

end LampSpeed.Transport
