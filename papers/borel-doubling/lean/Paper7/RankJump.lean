import Paper7.TreeEmbedding
import Paper7.TreeFlow

/-! # §3.5. Actual crossing scores at the excluded endpoint k = n -/

noncomputable section
open Paper7.Threshold
namespace Paper7.TreeGame
variable {n : ℕ}

/-- Group the rank routes by the color of their single step. -/
def rankSource (c : Palette n) (x : X n) : ℤ := if c ∈ (star x).out then 1 else 0

theorem rankSource_iff (c : Palette n) (x : X n) :
    rankSource c x = 1 ↔ ∃! i, outList x i = c := by
  have h : c ∈ Set.range (outList x) ↔ c ∈ (star x).out := by
    unfold outList
    rw [Ranks.range_sorted]
    rfl
  simp only [rankSource,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · intro a
    obtain ⟨i,hi⟩ := h.mpr a
    exact ⟨i,hi,fun j hj => (outList x).injective (hj.trans hi.symm)⟩
  · rintro ⟨i,hi,_⟩
    exact h.mp ⟨i,hi⟩

theorem rank_score {x : X n} {i : Palette n} (hi : i ∈ (star x).inc) (t : ℤ) :
    ∑ c : Palette n, flow [c] (rankSource c) t i x = if t < 0 then 0 else 1 := by
  rw [Finset.sum_eq_single i]
  · have ho := (linked' x i).mp hi
    have hn := (star x).unique hi
    simp [flow,edge,starts,height,rankSource,ho,show turn i (turn i x) = x from invol i x]
    split_ifs <;> omega
  · intro c _ h
    simp [flow,edge,h]
  · simp

end Paper7.TreeGame
