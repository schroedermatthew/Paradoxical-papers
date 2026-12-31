import Paper11.MarkedTrees
import Paper11.Systems

/-!
# Paper 11: the old trees have no cycles (Section 6.1)

The old edges act on the unmarked trees. A reduced walk that can be followed leads to a different tree, because the distance marks of Paper 3 distinguish the
vertices of a tree. The marked trees map to the unmarked trees, so they have no cycles either.
-/

namespace Paper11

open Set Paper3

namespace Kind

variable {d : ℕ} (K : Kind d)

/-- The old edges on the unmarked trees. -/
noncomputable def sys : Sys K.Col K.T where
  act := Kind.act
  t c := K.spec.fullTurn c
  inv c := ⟨fun x => (K.spec.fullTurn c).left_inv x, fun _ h => turn_mem_act h, fun _ h => K.spec.fullTurn_of_not_active c h⟩

variable {K}

theorem go_eq (w : List K.Col) (x : K.T) : K.sys.go w x = TreeSpec.walkEnd K.spec w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => exact ih _

theorem ok_take {w : List K.Col} {x : K.T} (h : K.sys.Ok w x) (k : ℕ) (hk : k < w.length) :
    TreeSpec.walkEnd K.spec (w.take k) x ∈ K.spec.toColorGraph.active w[k] := by
  induction w generalizing x k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons c w ih =>
    rcases k with _ | k
    · exact h.1
    · exact ih h.2 k (Nat.lt_of_succ_lt_succ hk)

/-- **The unmarked trees have no cycles.** -/
theorem forest_sys : K.sys.Forest := fun w h0 hr x hok hcl => by
  obtain ⟨h1, h2⟩ := K.spec.walkEnd_coords x w hr (ok_take hok)
  have h3 := (h2 RWord.nil).2
  rw [← go_eq, hcl, K.spec.foldr_step_nil w hr] at h3
  have h4 : 0 < w.length := List.length_pos_iff.2 h0
  have h5 : RWord.dist RWord.nil ⟨w, hr⟩ = w.length := RWord.dist_nil ⟨w, hr⟩
  exact x.2.2.2.2 RWord.nil ⟨w, hr⟩ (w.length - 1) x.2.1.1 h1 (by omega) (by omega) (congrFun h3 _)

/-- The marked trees have no cycles. -/
theorem forest_old : K.old.Forest :=
  forest_sys.pullback forget id (fun _ _ h h' => absurd h' h) (fun _ _ h => h) fun c x _ => forget_turnFun c x

end Kind

end Paper11
