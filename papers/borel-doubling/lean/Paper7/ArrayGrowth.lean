import Paper7.SectionGrowth
import Paper7.GrowthTransfer
import Paper7.ProfileHoles

/-! # Paper 7, §13.2. Transferring both conclusions along the array embedding -/

noncomputable section
open Paper7.Growth Paper7.Threshold Paper7.Barrier
open Paper7.Arrays.Example (T)
open Function Set Classical
namespace Paper7.TreeGame
open Garden

variable {n d : ℕ} {w : ℕ → ℝ}

theorem proposition3_array (hn : 2 ≤ n) {A : Set (T n)} (m : MeasurableSet A)
    (h : Barrier.Complete (move n) A) (hs : Summable w) :
    ∃ y, Estimate n w (arrayCounts A y) := by
  obtain ⟨x,hx⟩ := proposition3_tree hn (m.preimage phi_continuous.measurable)
    (h.pull phi (fun i z => phi_turn i z)) hs
  exact ⟨phi x,by rw [funext (same_counts A x)]; exact hx⟩

theorem proposition3_omitted_array (hn : 2 ≤ n) {f : T n → T n}
    (h : Within n d f) (hs : Summable w) :
    ∃ y, Estimate n w (arrayCounts (range f)ᶜ y) ∧
      ∃ B, ProfilesAt (move n) h.complete.dist B y := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨F,hF,_,eq⟩ := restrict_compression h
  obtain ⟨x,hx,B,rays⟩ := proposition3_omitted_tree hn hF hs
  have hc := complete_of_hits (A := (range F)ᶜ) hF.2.2.1
  have acts (i : Palette n) (y : X n) : phi (turn i y) = move n i (phi y) := phi_turn i y
  have er : (range F)ᶜ = phi ⁻¹' (range f)ᶜ := by rw [eq]; rfl
  refine ⟨phi x,?_,B,rays.profiles.map phi acts (hc.dist_map h.complete phi acts er)⟩
  rw [funext (same_counts _ x),← er]
  exact hx

end Paper7.TreeGame
