import Paper7.ArrayGrowth

/-! # Paper 7, §13.2. Growth of a Borel complete section -/

noncomputable section
open Paper7.Growth Paper7.Threshold Paper7.Barrier
open Paper7.Arrays.Example (Γ T)
open Function Set Classical
namespace Paper7.TreeGame
open Garden
variable {n : ℕ}

/-- The displayed lower bound, the exact growth rate and the distance
conclusion all refer to the same point. A weight at zero is immaterial. -/
theorem proposition3 (hn : 2 ≤ n) :
    (∀ A : Set (X n), MeasurableSet A → ∀ h : Barrier.Complete turn A,
      ∀ w : ℕ → ℝ, (∀ r, 1 ≤ r → 0 < w r) → Summable (fun r => w (r+1)) →
      ∃ x, Estimate n w (counts A x) ∧
        ((∃ d F, Within n d F ∧ A = (range F)ᶜ) →
          (∃ B, RaysAt x h.dist B) ∧
          ∀ r, ∃ z ∈ orbit x r, Disjoint (↑(orbit z r) : Set (X n)) A)) ∧
    (∀ A : Set (T n), MeasurableSet A → ∀ h : Barrier.Complete (move n) A,
      ∀ w : ℕ → ℝ, (∀ r, 1 ≤ r → 0 < w r) → Summable (fun r => w (r+1)) →
      ∃ y, Estimate n w (arrayCounts A y) ∧
        ((∃ d F, Within n d F ∧ A = (range F)ᶜ) →
          (∃ B, ProfilesAt (move n) h.dist B y) ∧
          ∀ r, ∃ z ∈ reach (move n) {y} r, Disjoint (↑(reach (move n) {z} r) : Set (T n)) A)) := by
  constructor
  · intro A m h w _ hs
    have sw : Summable w := (summable_nat_add_iff 1).mp hs
    by_cases ha : ∃ d F, Within n d F ∧ A = (range F)ᶜ
    · obtain ⟨d,F,hF,rfl⟩ := ha
      obtain ⟨x,hx,B,rays⟩ := proposition3_omitted_tree hn hF sw
      exact ⟨x,hx,fun _ => ⟨⟨B,rays⟩,rays.profiles.holes_reach h⟩⟩
    · obtain ⟨x,hx⟩ := proposition3_tree hn m h sw
      exact ⟨x,hx,fun a => (ha a).elim⟩
  · intro A m h w _ hs
    have sw : Summable w := (summable_nat_add_iff 1).mp hs
    by_cases ha : ∃ d F, Within n d F ∧ A = (range F)ᶜ
    · obtain ⟨d,F,hF,rfl⟩ := ha
      obtain ⟨y,hy,B,prof⟩ := proposition3_omitted_array hn hF sw
      exact ⟨y,hy,fun _ => ⟨⟨B,prof⟩,prof.holes_reach h⟩⟩
    · obtain ⟨y,hy⟩ := proposition3_array hn m h sw
      exact ⟨y,hy,fun a => (ha a).elim⟩

end Paper7.TreeGame
