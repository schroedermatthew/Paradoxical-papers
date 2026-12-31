import Paper11.SystemsTop
import Paper3.Loads

/-!
# Paper 11: from named edges to a graph with colors (Sections 1.1, 2.1 and 8.1)

The graphs of the paper are built from finitely many named swaps. A color of the graph is a union of parts of several swaps, given by a function `col` on the names
and the vertices. We turn such a system into a colored graph in the sense of Paper 3 and translate the notions we need: cycles, degrees, minimality and loads.
-/

namespace Paper11

open Set Paper3

variable {I X C : Type*} [TopologicalSpace X]

/-- Sides and colors for a system of named edges. -/
structure Paint (M : Sys I X) (C : Type*) where
  side : X → Bool
  side_lc : IsLocallyConstant side
  changes : ∀ i, ∀ x ∈ M.act i, side (M.t i x) = !side x
  col : I → X → C
  col_lc : ∀ i, IsLocallyConstant (col i)
  col_t : ∀ i, ∀ x ∈ M.act i, col i (M.t i x) = col i x
  proper : ∀ i j x, x ∈ M.act i → x ∈ M.act j → col i x = col j x → i = j

namespace Paint

variable {M : Sys I X} (Q : Paint M C)

/-- The points at which an edge of color `c` with the name `i` is present. -/
def dom (i : I) (c : C) : Set X := M.act i ∩ Q.col i ⁻¹' {c}

theorem isClopen_dom (hM : M.Top) (i : I) (c : C) : IsClopen (Q.dom i c) := (hM.clopen i).inter ((Q.col_lc i).isClopen_fiber c)

open Classical in
/-- The end of the edge of color `c`. -/
noncomputable def move (c : C) (x : X) : X := if h : ∃ i, x ∈ Q.dom i c then M.t h.choose x else x

theorem move_eq {i : I} {c : C} {x : X} (hx : x ∈ Q.dom i c) : Q.move c x = M.t i x := by
  have h : ∃ i, x ∈ Q.dom i c := ⟨i, hx⟩
  rw [move, dite_eq_left h]
  have h1 : h.choose = i := Q.proper _ _ x h.choose_spec.1 hx.1 ((show Q.col h.choose x = c from h.choose_spec.2).trans (Eq.symm hx.2))
  rw [h1]

theorem move_off {c : C} {x : X} (hx : ¬ ∃ i, x ∈ Q.dom i c) : Q.move c x = x := dite_eq_right hx

theorem dom_t {i : I} {c : C} {x : X} (hx : x ∈ Q.dom i c) : M.t i x ∈ Q.dom i c := ⟨Sys.t_mem hx.1, (Q.col_t i x hx.1).trans hx.2⟩

theorem move_move (c : C) (x : X) : Q.move c (Q.move c x) = x := by
  by_cases h : ∃ i, x ∈ Q.dom i c
  · obtain ⟨i, hi⟩ := h
    rw [Q.move_eq hi, Q.move_eq (Q.dom_t hi), Sys.t_t]
  · rw [Q.move_off h, Q.move_off h]

theorem continuous_move [Finite I] (hM : M.Top) (c : C) : Continuous (Q.move c) := continuous_iff_continuousAt.2 fun x => by
  by_cases h : ∃ i, x ∈ Q.dom i c
  · obtain ⟨i, hi⟩ := h
    refine ((hM.cont i).continuousAt (x := x)).congr ?_
    filter_upwards [(Q.isClopen_dom hM i c).2.mem_nhds hi] with y hy using (Q.move_eq hy).symm
  · refine continuousAt_id.congr ?_
    have h1 : IsClosed (⋃ i, Q.dom i c) := isClosed_iUnion_of_finite fun i => (Q.isClopen_dom hM i c).1
    filter_upwards [h1.isOpen_compl.mem_nhds fun h' => h (mem_iUnion.1 h')] with y hy
    exact (Q.move_off fun h' => hy (mem_iUnion.2 h')).symm

/-- **The colored graph of a system of named edges.** -/
noncomputable def graph [Finite I] (hM : M.Top) (hF : M.Forest) : ColorGraph X C where
  side := Q.side
  side_lc := Q.side_lc
  active c := {x | ∃ i, x ∈ Q.dom i c}
  active_clopen c := by
    rw [show {x | ∃ i, x ∈ Q.dom i c} = ⋃ i, Q.dom i c by ext x; simp]
    exact isClopen_iUnion_of_finite fun i => Q.isClopen_dom hM i c
  turn c := ⟨⟨Q.move c, Q.move c, Q.move_move c, Q.move_move c⟩, Q.continuous_move hM c, Q.continuous_move hM c⟩
  invol c x := Q.move_move c x
  stays c x := by
    rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change Q.move c x ∈ _
    rw [Q.move_eq hi]; exact Q.dom_t hi
  changes c x := by
    rintro ⟨i, hi⟩
    change Q.side (Q.move c x) = _
    rw [Q.move_eq hi]; exact Q.changes i x hi.1
  unique x c c' := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ h
    change Q.move c x = Q.move c' x at h
    rw [Q.move_eq hi, Q.move_eq hj] at h
    have hij : i = j := by
      by_contra hij
      refine hF [i, j] (by simp) (red_cons_cons.2 ⟨hij, red_singleton⟩) x ⟨hi.1, ?_, trivial⟩ ?_
      · rw [h]; exact Sys.t_mem hj.1
      · change M.t j (M.t i x) = x
        rw [h, Sys.t_t]
    subst hij
    exact (Eq.symm hi.2).trans hj.2

section Graph

variable [Finite I] (hM : M.Top) (hF : M.Forest)

theorem mem_active {c : C} {x : X} : x ∈ (Q.graph hM hF).active c ↔ ∃ i, x ∈ M.act i ∧ Q.col i x = c := Iff.rfl

theorem turn_eq {i : I} {x : X} (hx : x ∈ M.act i) : (Q.graph hM hF).turn (Q.col i x) x = M.t i x := Q.move_eq (i := i) ⟨hx, rfl⟩

theorem adj_iff {x y : X} : (Q.graph hM hF).toSimpleGraph.Adj x y ↔ ∃ i, x ∈ M.act i ∧ M.t i x = y := by
  constructor
  · rintro ⟨c, ⟨i, hi⟩, h⟩
    exact ⟨i, hi.1, (Q.move_eq hi).symm.trans h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨Q.col i x, ⟨i, hi, rfl⟩, (Q.turn_eq hM hF hi).trans h⟩

/-- **The graph has no cycles.** -/
theorem isForest : (Q.graph hM hF).IsForest := by
  -- the names of the edges of a walk
  have hw : ∀ {x y : X} (q : (Q.graph hM hF).toSimpleGraph.Walk x y), q.edges.Nodup → ∃ w : List I, w.length = q.length ∧ Red w ∧ M.Ok w x ∧ M.go w x = y ∧
      ∀ j ∈ w.head?, s(x, M.t j x) ∈ q.edges := by
    intro x y q
    induction q with
    | nil => exact fun _ => ⟨[], rfl, red_nil, trivial, rfl, by simp⟩
    | @cons u v y h q ih =>
      intro hn
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hn
      obtain ⟨w, h1, h2, h3, h4, h5⟩ := ih hn.2
      obtain ⟨i, hi, rfl⟩ := (Q.adj_iff hM hF).1 h
      refine ⟨i :: w, by simp [h1], ?_, ⟨hi, h3⟩, h4, ?_⟩
      · rcases w with _ | ⟨j, w⟩
        · exact red_singleton
        · refine red_cons_cons.2 ⟨fun hij => hn.1 ?_, h2⟩
          have h6 := h5 j (by simp)
          rw [← hij, Sys.t_t] at h6
          rw [Sym2.eq_swap]; exact h6
      · intro j hj
        obtain rfl : i = j := by simpa using hj
        simp
  intro x q hq
  obtain ⟨w, h1, h2, h3, h4, -⟩ := hw q hq.edges_nodup
  exact hF w (fun h => by have h5 := hq.three_le_length; rw [h, List.length_nil] at h1; omega) h2 x h3 h4

/-- **Minimality** from closed invariant sets. -/
theorem minimal (h : ∀ A : Set X, IsClosed A → A.Nonempty → (∀ i, ∀ x ∈ A, x ∈ M.act i → M.t i x ∈ A) → A = univ) : (Q.graph hM hF).Minimal := fun x => by
  rw [dense_iff_closure_eq]
  refine h _ isClosed_closure ⟨x, subset_closure (SimpleGraph.Reachable.refl x)⟩ fun i y hy hyi => ?_
  -- near a point of the closure the edge `i` stays inside the component
  rw [mem_closure_iff] at hy ⊢
  intro O hO hyO
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hy (M.t i ⁻¹' O ∩ M.act i) ((hO.preimage (hM.cont i)).inter (hM.clopen i).2) ⟨hyO, hyi⟩
  exact ⟨M.t i z, hz1, hz3.trans (SimpleGraph.Adj.reachable ((Q.adj_iff hM hF).2 ⟨i, hz2, rfl⟩))⟩

end Graph

end Paint

end Paper11
