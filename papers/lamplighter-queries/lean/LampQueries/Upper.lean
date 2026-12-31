import LampQueries.Residue
import LampQueries.Scale

/-! # §5. Simultaneous upper rule with explicit constants -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries
open Box

theorem theorem1_upper {δ : ℝ} (pos : 0 < δ) (hi : δ ≤ 1) :
    ∃ (u : X → ℤ) (F : Finset W),
      Reads F u ∧ Correct u δ ∧ Rank u δ ∧
      (∀ m : ℕ, ∀ hm : 2 ≤ m, Cyclic (modOut hm ∘ u) δ ∧ Reads F (modOut hm ∘ u)) ∧
      Real.log F.card ≤ 48/δ * Real.log (2/δ) ∧
      ∀ v ∈ F, (wordLength v:ℝ) ≤ 2352/δ^2 := by
  let N := side δ
  let u := rule (side_pos pos) (depth N)
  have loc : Reads (inputs N (depth N)) u := reads _ _
  have cor : Correct u δ :=
    ⟨loc.measurable,fun _ hs => (defect (side_pos pos) hs).trans (risk_le pos)⟩
  exact ⟨u,inputs N (depth N),loc,cor,cor.rank,fun _ hm =>
    ⟨cor.cyclic hm,loc.comp _⟩,log_count pos hi,fun _ => radius_le pos hi⟩

end LampQueries
