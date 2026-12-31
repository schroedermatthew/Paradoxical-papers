import ExceptionalSets.BallCost
import ExceptionalSets.GaugeTransfer

/-! §4.3. The full local assertion with one common lower constant. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

theorem theorem1
    {a : ℤ_[p]ˣ} {X : Set ℤ_[p]} (H : Exhaustion (generators a) X)
    (ord : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    IsClosed H.stages.F ∧ IsNowhereDense H.stages.F ∧
      ∃ K ⊆ H.stages.F, K.Nonempty ∧ IsCompact K ∧ Minimal (generators a) K ∧
        ∀ O, IsOpen O → (K ∩ O).Nonempty →
          (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            (∀ᶠ s : ℕ in atTop, c*(p:ℝ)^s / s ≤ count s (K ∩ O)) ∧
            CoverCost (K ∩ O) C c) ∧
          Tendsto (box (K ∩ O)) atTop (𝓝 1) ∧ dimH (K ∩ O) = 1 := by
  apply theorem1_of_six _ H ord
  intro u β b Y order near _ bl
  exact ⟨_,1,gaugeConst_pos hp.out.two_le _,one_pos,lemma6_finite u β b Y order near bl⟩

end ExceptionalSets
