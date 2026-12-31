import LampQueries.Random

/-! # §§1–4. All three lower conclusions of Theorem 1 -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries
open Random

/-- The algorithm's private randomness is the first coordinate of a product
law. The event of returning the correct value requires an actual finite run. -/
def Lower {α : Type} (n : ℕ) (p : X → α) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Strategy α), approximates μ p P →
    (1/1024 < (μ.prod ν).real (leaves P {x | (wordLength x:ℝ) < radius n})) ∧
    (∀ q : ℕ, 0 < q → 2^18*(q:ℝ)^4 < ((n:ℝ)/2)^((n:ℝ)/2) →
      1/1024 < (μ.prod ν).real (exceeds P q)) ∧
    ∀ F : Finset W, (μ.prod ν) (leaves P F) = 0 →
      (n/2:ℝ)*Real.log (n/2) ≤ Real.log F.card

variable {n m : ℕ} {δ : ℝ}

theorem Hard.lower {α : Type} [MeasurableSpace α] {p : X → α} (h : Hard n p)
    (large : 4 ≤ n) : Lower n p := by
  intro Ω _ μ _ P err
  have le : 2 ≤ n := by omega
  refine ⟨radius_tail h le err,fun _ => depth_tail h le err,?_⟩
  intro F e
  exact (Random.fixed h le err F (by simp [measureReal_def,e])).1

theorem theorem1_cyclic {p : X → Fin m} (h : Cyclic p δ) (hm : 2 ≤ m) (pos : 0 < δ)
    (hn : n = ⌊1/(2048*δ)⌋₊) (large : 4 ≤ n) : Lower n p :=
  (h.hard hm pos hn large).lower large

theorem theorem1_rank {u : X → ℤ} (h : Rank u δ) (pos : 0 < δ)
    (hn : n = ⌊1/(2048*δ)⌋₊) (large : 4 ≤ n) :
    Lower n u ∧ ∃ k, |ν.real (upper u k)-1/2| ≤ δ/2 ∧ Lower n (predBit k ∘ u) := by
  obtain ⟨a,k,b,c⟩ := h.hard pos hn large
  exact ⟨a.lower large,k,b,c.lower large⟩

end LampQueries
