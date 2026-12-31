import Paper7.TreeRadius
import Paper7.BarrierVolume

/-! # Paper 7, §13.2. Transfer growth to the full array space

The array of a rooted tree sees exactly the original orbit ball. This
transports both the lower bound and the sharp upper exponential rate. -/

noncomputable section
open Paper7.Arrays.Example (Γ T)
open Paper7.Threshold Paper7.Growth Paper7.Barrier Set Function Filter Topology Classical
namespace Paper7.TreeGame
variable {n : ℕ}

theorem array_ball (x : X n) (r : ℕ) :
    reach (move n) {phi x} r = (orbit x r).image phi := by
  unfold orbit
  induction r with
  | zero => simp [reach]
  | succ r ih =>
    rw [reach,reach,ih]
    ext y
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨z,hz,rfl⟩|⟨i,_,⟨z,hz,rfl⟩,rfl⟩)
      · exact ⟨_,.inl hz,rfl⟩
      · exact ⟨_,.inr ⟨i,z,hz,rfl⟩,phi_turn i z⟩
    · rintro ⟨z,hz,rfl⟩
      rcases hz with h|⟨i,z,hz,rfl⟩
      · exact .inl ⟨_,h,rfl⟩
      · exact .inr ⟨i,_,⟨_,hz,rfl⟩,(phi_turn i z).symm⟩

def arrayCounts (A : Set (T n)) (x : T n) (r : ℕ) : ℝ :=
  ((reach (move n) {x} r).filter (· ∈ A)).card

theorem same_counts (A : Set (T n)) (x : X n) (r : ℕ) :
    arrayCounts A (phi x) r = counts (phi ⁻¹' A) x r := by
  unfold arrayCounts counts
  rw [array_ball,Finset.filter_image,Finset.card_image_of_injective _ phi_injective]
  rfl

theorem growth_transfer (A : Set (T n)) (m : MeasurableSet A)
    (h : Complete (move n) A) (w : ℕ → ℝ)
    (tree : ∀ B : Set (X n), MeasurableSet B → Complete turn B →
      ∃ x : X n, (∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, c*w r*(2*n:ℝ)^r ≤ counts B x r) ∧
        Tendsto (fun r => counts B x r ^ ((r:ℝ)⁻¹)) atTop (𝓝 (2*n:ℝ))) :
    ∃ y : T n, (∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, c*w r*(2*n:ℝ)^r ≤ arrayCounts A y r) ∧
      Tendsto (fun r => arrayCounts A y r ^ ((r:ℝ)⁻¹)) atTop (𝓝 (2*n:ℝ)) := by
  obtain ⟨x,hx⟩ := tree (phi ⁻¹' A) (m.preimage phi_continuous.measurable)
    (h.pull phi (fun i z => phi_turn i z))
  exact ⟨phi x,by simpa only [same_counts] using hx⟩

end Paper7.TreeGame
