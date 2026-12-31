import Paper2.RootedMarks

/-!
Changing a single distance mark uniformly on the whole rooted tree
preserves all compatibility and separation conditions. Moving the
changed index to infinity gives distinct approximations to every point.
-/

namespace Paper2.Rooted.Rules
open Marks Filter Topology

variable {C S : Type} {d : ℕ} (D : Rules C S d)

/-- Apply the same palette permutation at every vertex for each index.
The underlying rooted tree, including every bit, stays fixed. -/
def recolor (σ : ∀ j, Equiv.Perm (Palette d j)) (z : D.Full) : D.Full :=
  ⟨(z.val.1, fun w j => σ j (z.val.2 w j)), by
    refine ⟨?_, ?_, ?_⟩
    · intro w i u h
      exact funext fun j => congrArg (σ j) (congrFun (z.property.1 w i u h) j)
    · intro w i u
      exact funext fun j => congrArg (σ j) (congrFun (z.property.2.1 w i u) j)
    · intro w v j hn hl hc hv
      exact (σ j).injective.ne (z.property.2.2 w v j hn hl hc hv)⟩

theorem recolor_move (σ : ∀ j, Equiv.Perm (Palette d j)) (z : D.Full) (i : C) :
    D.move i (D.recolor σ z) = D.recolor σ (D.move i z) := rfl

/-- Swap the root color at index n+1 with a different color. Applying
the swap globally keeps repeated descriptions of the same vertex equal. -/
theorem change_one_mark (hd : 0 < d) (z : D.Full) (n : ℕ) :
    ∃ y : D.Full, y ≠ z ∧ y.val.1 = z.val.1 ∧
      ∀ w j, j ≠ n+1 → y.val.2 w j = z.val.2 w j := by
  classical
  have hs : 0 < ∑ l ∈ Finset.range (n+1), (d-1)^l := by
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0, by simp, by simp⟩
  have : NeZero (d * ∑ l ∈ Finset.range (n+1), (d-1)^l) := ⟨(Nat.mul_pos hd hs).ne'⟩
  obtain ⟨b, hb⟩ := exists_ne (z.val.2 [] (n+1))
  let σ : ∀ j, Equiv.Perm (Palette d j) :=
    Function.update (fun _ => Equiv.refl _) (n+1) (Equiv.swap (z.val.2 [] (n+1)) b)
  refine ⟨D.recolor σ z, ?_, rfl, ?_⟩
  · intro h
    have he := congrArg (fun y : D.Full => y.val.2 [] (n+1)) h
    exact hb (by simpa [recolor, σ] using he)
  · intro w j hj
    simp [recolor, σ, Function.update_of_ne hj]

variable [TopologicalSpace S]

/-- The marked space has no isolated point whenever the degree bound
is positive. Neither finiteness of the star types nor discreteness of
their topology is needed here. -/
theorem full_perfect (hd : 0 < d) : PerfectSpace D.Full := by
  constructor
  intro z _
  choose y hy htree hlabels using D.change_one_mark hd z
  have hlim : Tendsto y atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    rw [Prod.tendsto_iff]
    constructor
    · exact tendsto_const_nhds.congr (fun n => (htree n).symm)
    · apply tendsto_pi_nhds.mpr
      intro w
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop j] with n hn
      exact (hlabels n w j (by omega)).symm
  apply accPt_iff_nhds.mpr
  intro U hU
  obtain ⟨n, hn⟩ := (hlim.eventually hU).exists
  exact ⟨y n, ⟨hn, Set.mem_univ _⟩, hy n⟩

instance [NeZero d] : PerfectSpace D.Full := D.full_perfect (NeZero.pos d)

end Paper2.Rooted.Rules
