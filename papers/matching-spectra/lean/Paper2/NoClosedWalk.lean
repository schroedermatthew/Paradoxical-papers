import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Paper2.Graph

/-!
A nonempty finite family of oriented edges in a forest cannot always
continue without immediately reversing. Edge names may be repeated, and
the successor is not required to be unique.
-/

namespace Paper2.Graph

variable {V I E : Type*} [TopologicalSpace V] {G : Graph V I}

omit [TopologicalSpace V] in
/-- There is no non-backtracking closed walk in a forest. Even the
weaker hypothesis that every listed oriented edge admits some
non-backtracking continuation among the listed edges is impossible. -/
theorem no_closed_walk {H : SimpleGraph V} (hg : H.IsAcyclic)
    {x y : E → V} {w : List E} (hw : w ≠ [])
    (hedge : ∀ e ∈ w, H.Adj (x e) (y e))
    (hnext : ∀ e ∈ w, ∃ f ∈ w, y e = x f ∧ x e ≠ y f) : False := by
  classical
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw
  -- A continuation cannot revisit the path: the only adjacent vertex
  -- already on it is its penultimate vertex.
  have grow (n : ℕ) : ∃ e ∈ w, ∃ p : H.Walk (x a) (y e),
      p.IsPath ∧ p.penultimate = x e ∧ p.length = n + 1 := by
    induction n with
    | zero =>
      exact ⟨a, ha, (hedge a ha).toWalk, (hedge a ha).isPath_toWalk, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨e, he, p, hp, hprev, hlen⟩ := ih
      obtain ⟨f, hf, hlink, hne⟩ := hnext e he
      have h : H.Adj (y e) (y f) := hlink.symm ▸ hedge f hf
      have hnew : y f ∉ p.support := fun hy =>
        hne ((hg.eq_penultimate_of_adj_end hp h hy).trans hprev).symm
      exact ⟨f, hf, p.concat h, hp.concat hnew h,
        (p.penultimate_concat h).trans hlink, by rw [p.length_concat, hlen]⟩
  -- In a forest each such path is shortest, so its length is bounded
  -- by the largest distance from the starting vertex to a listed end.
  obtain ⟨b, _, hmax⟩ := w.toFinset.exists_max_image (fun e => H.dist (x a) (y e))
    ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨e, he, p, hp, _, hlen⟩ := grow (H.dist (x a) (y b))
  obtain ⟨q, hq, hdist⟩ := p.reachable.exists_path_of_dist
  have heq : p = q := Subtype.mk.inj ((hg.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [heq, hdist] at hlen
  exact (Nat.not_succ_le_self _) (hlen ▸ hmax e (List.mem_toFinset.mpr he))

/-- For properly named edges, unequal successive names suffice to
exclude an immediate reversal. -/
theorem no_closed_walk_colors (hg : G.graph.IsAcyclic)
    {x y : E → V} {c : E → I} {w : List E} (hw : w ≠ [])
    (hedge : ∀ e ∈ w, x e ∈ G.active (c e) ∧ G.turn (c e) (x e) = y e)
    (hnext : ∀ e ∈ w, ∃ f ∈ w, y e = x f ∧ c e ≠ c f) : False := by
  apply no_closed_walk (x := x) (y := y) hg hw (fun e he => ⟨c e, hedge e he⟩)
  intro e he
  obtain ⟨f, hf, hlink, hne⟩ := hnext e he
  obtain ⟨ha, ht⟩ := hedge e he
  obtain ⟨hb, hu⟩ := hedge f hf
  refine ⟨f, hf, hlink, fun hrev => hne (G.unique (x f) _ _ ?_ hb ?_)⟩
  · rw [← hlink, ← ht]
    exact G.stays _ _ ha
  · rw [hu, ← hlink, ← ht, G.invol, hrev]

end Paper2.Graph
