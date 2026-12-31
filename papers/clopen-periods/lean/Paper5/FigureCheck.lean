import Paper5.CycleOrbit

/-! # Figure 3 with distinct heads -/

open Paper5
open scoped Classical
namespace Paper5.FigureCheck
open Paper5.Arrows
-- A real unique-head system on an infinite vertex set, with k = 1.
private def dest (v : ℕ) : Bool → Bool → ℕ
  | false, false => if v < 2 then 1-v else 4*v+2
  | false, true => 4*v+3
  | true, false => 4*v+4
  | true, true => 4*v+5

private theorem uniqueHead : Arrows.Unique dest := by
  intro v w b d c e h
  cases b <;> cases d <;> cases c <;> cases e <;> simp [dest] at *
  all_goals try split_ifs at h
  all_goals omega

private theorem criticalPair : Cycle dest (fun _ => false) [0,1].toFinset := by
  apply (critical_cycle_iff uniqueHead).mpr
  constructor
  · intro clear
    apply clear _ (Finset.Subset.refl _) (by simp)
    intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> exact ⟨false,by simp [dest]⟩
  · intro s hs t ht hn edge
    obtain ⟨v,hv⟩ := hn
    obtain ⟨c,hc⟩ := edge v hv
    have hv' := hs.1 (ht hv)
    have hc' := hs.1 (ht hc)
    simp at hv' hc'
    have both : 0 ∈ t ∧ 1 ∈ t := by
      rcases hv' with rfl | rfl <;> cases c <;> simp [dest] at hc' hc
      · exact ⟨hv,hc⟩
      · exact ⟨hc,hv⟩
    apply hs.2
    intro u hu
    simp at hu
    rcases hu with rfl | rfl
    · exact ht both.1
    · exact ht both.2

theorem two_weights (q : ℕ → Bool) : patternWeight q (moment dest) [0,1] ∅ =
    match q 0, q 1 with
    | false, false => 0
    | true, true => -1
    | _, _ => 1 := by
  rw [Cycle.pattern uniqueHead q [0,1] (by simp) (by
    rw [Subsingleton.elim (fun a b : ℕ => Classical.propDecidable (a = b)) instDecidableEqNat]
    exact criticalPair)]
  cases e : q 0 <;> cases f : q 1 <;> norm_num [Zeros,e,f]

theorem allowed_pair (q : ℕ → Bool) (h : Permitted dest q) : q 0 = true ∨ q 1 = true := by
  by_contra! h'
  exact h _ criticalPair.1 (((Cycle.survives_iff (γ := q) uniqueHead criticalPair).mpr
    (by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl <;> simp_all)).returns)
end Paper5.FigureCheck
