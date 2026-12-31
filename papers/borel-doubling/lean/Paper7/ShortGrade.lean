import Paper7.ShortCapacity

/-! # Paper 7, §15.4. A bounded score on net traversals -/

noncomputable section
open Paper7.Threshold Set Classical
namespace Paper7.TreeGame.ShortData
variable {n : ℕ} {f : X n → X n} {short : Prop} (D : ShortData f short)

def grade (p u l : ℤ) : ℕ :=
  if 0 < p then
    if 0 < l then 5 else if 2 ≤ u then 4 else
      if 1 ≤ u then (if 2 ≤ p then 3 else 2) else 1
  else 0

def score (i : Palette n) (x : X n) := grade (D.p i x) (D.u i x) (D.lastNet i x)

theorem measurable_score (i : Palette n) : Measurable (D.score i) := by
  have m : Measurable (fun a : ℤ × ℤ × ℤ => grade a.1 a.2.1 a.2.2) := Measurable.of_discrete
  exact m.comp ((D.meas_p i).prodMk ((D.meas_u i).prodMk (D.meas_lastNet i)))

theorem pos (x : X n) (i : Palette n) : 0 < D.score i x ↔ 0 < D.p i x := by
  unfold score grade
  split_ifs <;> omega

theorem cap (x : X n) (i : Palette n) : D.score i x ≤ 5 := by
  unfold score grade
  split_ifs <;> decide

theorem high {x : X n} {i : Palette n} :
    (2 ≤ D.score i x → 1 ≤ D.u i x) ∧
    (3 ≤ D.score i x → 2 ≤ D.p i x + D.L i (turn i x)) ∧
    (4 ≤ D.score i x → 2 ≤ D.u i x + D.L i (turn i x)) ∧
    (5 ≤ D.score i x → 1 ≤ D.L i (turn i x)) := by
  have mid := (D.nonneg i (turn i x)).2.1
  have last := (D.nonneg i (turn i x)).2.2
  have rev := (D.nonneg i x).2.2
  have fact : 0 < D.p i x → 0 < D.lastNet i x → 1 ≤ D.u i x := by
    unfold u
    omega
  have le : D.u i x ≤ D.p i x := min_le_left _ _
  have hl : D.lastNet i x ≤ D.L i (turn i x) := sub_le_self _ rev
  unfold score grade
  split_ifs <;> omega

theorem high_short (hs : short) {x : X n} {i : Palette n} (h : 2 ≤ D.score i x) :
    1 ≤ D.L i (turn i x) := by
  have hu := D.high.1 h
  have hl := (D.nonneg i x).2.2
  unfold u lastNet at hu
  rw [D.skip hs] at hu
  omega

theorem low {x : X n} {i : Palette n} (hi : i ∈ (star x).out) :
    let y := turn i x
    (D.score i y ≤ 1 → D.p i y ≤ D.F i x) ∧
    (D.score i y ≤ 2 → D.p i y ≤ 1 - D.lastNet i y) ∧
    (D.score i y ≤ 3 → D.p i y ≤ 2 * (1 - D.lastNet i y)) ∧
    (D.score i y ≤ 4 → 0 < D.p i y → D.lastNet i y ≤ 0) := by
  dsimp only
  have h := (linked x i).mp hi
  have hf := D.start_bound h
  have hl := D.last_bound h
  have h0 := (D.nonneg i x).1
  have pt := D.point i (turn i x)
  have le : D.lastNet i (turn i x) ≤ 1 :=
    (sub_le_self _ (D.nonneg i _).2.2).trans hl
  rw [invol i x] at hf pt
  unfold score grade
  split_ifs <;> omega

end Paper7.TreeGame.ShortData
