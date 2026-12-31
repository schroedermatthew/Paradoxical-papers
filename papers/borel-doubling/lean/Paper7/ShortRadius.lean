import Paper7.ShortCounts
import Paper7.ShortPromotion
import Paper7.MeetingScore
import Paper7.RadiusComparison

/-! # Paper 7, Theorem C. Compression radii on the two test spaces

For the radius bounds the original paths can be used directly. The
net counts of ShortCapacity include both orientations on every edge.
-/

noncomputable section
open Paper7.Threshold Set Classical
open Paper7.Arrays.Example (T)
namespace Paper7.TreeGame
variable {n r : ℕ} [NeZero n]

theorem no_short_compression (hn : 2 ≤ n) (hr : r ≤ 3) (cases : r ≤ 2 ∨ 3 ≤ n)
    {f : X n → X n} (h : Within n r f) : False := by
  obtain ⟨D⟩ := short_counts hr h
  have reach : Barrier.Complete turn (range f)ᶜ := by
    have eq : move n (Z := X n) = turn := funext fun i => funext fun x => generator_turn i x
    rw [← eq]
    exact h.complete
  exact score_impossible hn h.1 h.2.1 (products n r) h.moves reach D.p D.meas_p
    D.divergence 5 D.score D.measurable_score (fun x i _ => D.pos x i)
    (fun x i _ => D.cap x i) (D.promote hn cases)

theorem radius_three (hn : 2 ≤ n) : 3 ≤ least n (X n) := by
  apply le_iInf
  rintro ⟨r,f,h⟩
  have b : 3 ≤ r := by
    by_contra! small
    exact no_short_compression hn (by omega) (.inl (by omega)) h
  exact_mod_cast b

theorem radius_four (hn : 3 ≤ n) : 4 ≤ least n (X n) := by
  apply le_iInf
  rintro ⟨r,f,h⟩
  have b : 4 ≤ r := by
    by_contra! small
    exact no_short_compression (by omega) (by omega) (.inr hn) h
  exact_mod_cast b

theorem theoremC_radii (hn : 2 ≤ n) :
    3 ≤ least n (X n) ∧ least n (X n) ≤ least n (T n) ∧
    least n (T n) ≤ 2 * least n (X n) ∧ (3 ≤ n → 4 ≤ least n (X n)) :=
  ⟨radius_three hn,radius_comparison.1,radius_comparison.2,radius_four⟩

end Paper7.TreeGame
