import Paper7.PortStarBase

/-! # Paper 7, §12.4. The continuous parent reader

Every star has at least two distinct outgoing positions. The least
nonzero one is therefore well defined, even on the exceptional stars
outside the sample. Its value depends only on the star at the root.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold
namespace Paper7.TreeGame.Port

namespace Reader

variable {n : ℕ} [NeZero n]

theorem available (s : Star n) : (s.out.erase 0).Nonempty := by
  apply Finset.card_pos.mp
  have hn := NeZero.ne n
  by_cases h : 0 ∈ s.out
  · rw [Finset.card_erase_of_mem h,s.sizeOut]
    omega
  · rw [Finset.erase_eq_of_notMem h,s.sizeOut]
    omega

def least (s : Star n) : Palette n := (s.out.erase 0).min' (available s)

theorem present (s : Star n) : least s ≠ 0 ∧ least s ∈ s.out :=
  Finset.mem_erase.mp (Finset.min'_mem _ (available s))

def parent (x : X n) := turn (least (star x)) x

theorem cont : Continuous (parent (n := n)) := by
  have hc : Continuous (fun p : Palette n × X n => turn p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr continuous_turn
  exact hc.comp ((local_star.comp least).continuous.prodMk continuous_id)

theorem moves (x : X n) : ∃ i, turn i x = parent x :=
  ⟨least (star x),rfl⟩

end Reader
end Paper7.TreeGame.Port
