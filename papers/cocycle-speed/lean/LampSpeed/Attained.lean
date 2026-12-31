import LampSpeed.Sharp
import LampSpeed.Lower

/-! §5. Apply both theorems on the same example, including nonintegral
speeds. In particular the inequality in Theorem A cannot be strict. -/

open LampSpeed.Strip LampSpeed.Wreath MeasureTheory
noncomputable section
namespace LampSpeed

lemma rank_power (k : ℕ) : rank (Fin k → R) = k := Module.finrank_fin_fun _

theorem attained (k b : ℕ) (hk : 0 < k) (hb : 0 < b) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : MulAction (Wreath (Fin k → R)) X)
      (μ : Measure X) (t : Transport (Wreath (Fin k → R)) (Fin b → R) μ),
      StandardBorelSpace X ∧ IsProbabilityMeasure μ ∧
      ErgodicSMul (Wreath (Fin k → R)) X μ ∧
      (∀ᵐ x ∂μ, ∀ g : Wreath (Fin k → R), g • x = x → g = 1) ∧
      (∀ w, t.Moment w) ∧ (∀ g, t.mean g = t.mean tau * g.ht) ∧
      (k:ℝ) ≤ b * |t.mean tau| ∧ ¬ (k:ℝ) < b * |t.mean tau| := by
  obtain ⟨X,m,act,μ,t,hstd,hp,he,hfree,_,_,_,_,_,hm,hd⟩ := theoremB k b hk hb
  let z := Pi.basisFun R (Fin k)
  let gen := Pi.basisFun R (Fin b)
  have h := hm (wordNorm gen gen.span_eq)
  have hA := theoremA t z z.span_eq gen gen.span_eq (by rwa [rank_power])
    (h tau) (fun j => h (put (z j)))
  rw [rank_power, rank_power] at hA
  refine ⟨X,m,act,μ,t,hstd,hp,he,hfree,hm,hA.1,hA.2,?_⟩
  rw [hd, abs_of_pos (by positivity), mul_div_cancel₀ _ (by positivity)]
  exact lt_irrefl _

/-- Once the lamp means vanish, (4) holds for arbitrary weights, including
every finite probability distribution on the background writes. -/
theorem all_drifts {X M N : Type} [MeasurableSpace X] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [MulAction (Wreath M) X] {μ : Measure X}
    [IsProbabilityMeasure μ] (t : Transport (Wreath M) N μ) {r s : ℕ}
    (z : Fin r → M) (hz : Submodule.span R (Set.range z) = ⊤)
    (gen : Fin s → N) (hg : Submodule.span R (Set.range gen) = ⊤) (hk : 0 < rank M)
    (ht : Integrable (fun x => (length gen hg (t.C tau x) : ℝ)) μ)
    (hl : ∀ j, Integrable (fun x => (length gen hg (t.C (put (z j)) x) : ℝ)) μ)
    {I : Type} [Fintype I] (Z : I → M) (p : I → ℝ) :
    (rank M:ℝ) ≤ rank N * |t.mean tau + ∑ i, p i * t.mean (put (Z i))| := by
  obtain ⟨h,hk'⟩ := theoremA t z hz gen hg hk ht hl
  have hz' (x : M) : t.mean (put x) = 0 := by simpa [put] using h (put x)
  simpa only [hz', mul_zero, Finset.sum_const_zero, add_zero] using hk'

/-- A single forward shift can have identity output whenever 0 < k < b. -/
theorem Phase.small_shift {k b : ℕ} [NeZero b] (hk : 0 < k) (hkb : k < b) :
    ∃ p : Phase.Orbit k b, Phase.code (Phase.tau k) p = 1 ∧
      Phase.label (Phase.rot (Phase.tau k) p) ≠ Phase.label p := by
  let p : Phase.Orbit k b := ⟨k,1,by simp⟩
  have hp : Phase.label p = k := ZMod.val_natCast_of_lt hkb
  have hq : Phase.label (Phase.rot (Phase.tau k) p) = 0 := by
    simp [Phase.label, Phase.rot, Phase.tau, p]
  refine ⟨p, Phase.Lamp.ext ?_ ?_, by omega⟩
  · simp [Phase.code, Phase.tau]
  · change Phase.carry (Phase.tau k) p = 0
    rw [Phase.carry, hp, hq]
    simp [Phase.tau]

end LampSpeed
