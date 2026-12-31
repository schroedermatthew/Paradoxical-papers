import Paper7.LayerColorStar
import Paper7.LayerQuotientEdges
import Paper7.BundleGraph

/-! # Paper 7, §14.3. The measurable involutions of the layered graph

The graph at each color is the symmetrization of a partial map to
children. The disjoint incoming and outgoing palettes make this graph
single-valued, including at the bottom where there are no parents.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.TreeGame (Opp)
namespace Paper7.Layer.Coloring

variable {G : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    [MeasurableSpace (List (Fin (n+1)))]
    {j : Fin (n+1) → Cyclic n × G →* G} (C : Coloring j)

def Arc (k : Palette n) (v u : Site j) : Prop :=
  ∃ i, C.out v i = k ∧ child j v i = u

def Adj (k : Palette n) (v u : Site j) : Prop :=
  C.Arc k v u ∨ C.Arc k u v

variable {C} {k : Palette n} {u v w : Site j}

theorem Arc.arrival (h : C.Arc k v u) : ∃ b, C.inc u b = k ∧ parent j u b = v := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact C.out_child v i

theorem Arc.forward (a : C.Arc k v u) (b : C.Arc k v w) : u = w := by
  obtain ⟨i,rfl,rfl⟩ := a
  obtain ⟨l,e,rfl⟩ := b
  rw [C.out_inj _ e]

theorem Arc.backward (a : C.Arc k u v) (b : C.Arc k w v) : u = w := by
  obtain ⟨i,rfl,rfl⟩ := a.arrival
  obtain ⟨l,e,rfl⟩ := b.arrival
  rw [C.inc_inj _ e]

theorem Arc.conflict (a : C.Arc k v u) (b : C.Arc k w v) : False := by
  obtain ⟨i,e,_⟩ := a
  obtain ⟨l,f,_⟩ := b.arrival
  exact C.sep v l i (f.trans e.symm)

theorem Adj.unique (a : C.Adj k v u) (b : C.Adj k v w) : u = w := by
  rcases a with a|a <;> rcases b with b|b
  · exact a.forward b
  · exact (a.conflict b).elim
  · exact (b.conflict a).elim
  · exact a.backward b

theorem Adj.symm (h : C.Adj k v u) : C.Adj k u v := Or.symm h

theorem Adj.opposite (h : C.Adj k v u) : Opp (C.star v) k (C.star u) := by
  rcases h with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact C.edge _ _
  · exact .inr ⟨(C.mem_inc _ _).mpr (C.out_child u i |>.imp fun _ h => h.1),
      (C.mem_out _ _).mpr ⟨i,rfl⟩⟩

variable (C)

def inside (v : Site j) (k : Palette n) : Prop := ∃ u, C.Adj k v u

def step (k : Palette n) (v : Site j) : Site j :=
  if h : C.inside v k then h.choose else v

theorem travel (k : Palette n) (v : Site j) :
    C.Adj k v (C.step k v) ∨ ((¬ ∃ u, C.Adj k v u) ∧ C.step k v = v) := by
  unfold step
  split
  · exact .inl (Exists.choose_spec ‹C.inside v k›)
  · exact .inr ⟨‹¬ C.inside v k›,rfl⟩

theorem via (h : C.Adj k v u) : C.step k v = u :=
  (C.travel k v).elim (fun e => e.unique h) (fun e => (e.1 ⟨_,h⟩).elim)

theorem edges (v : Site j) (k : Palette n) (h : C.inside v k) :
    C.inside (C.step k v) k ∧ C.step k (C.step k v) = v ∧
    Opp (C.star v) k (C.star (C.step k v)) := by
  obtain ⟨u,hu⟩ := h
  rw [C.via hu]
  exact ⟨⟨_,hu.symm⟩,C.via hu.symm,hu.opposite⟩

theorem internal_out (v : Site j) (i : Fin (n+1)) : C.inside v (C.out v i) :=
  ⟨_,.inl ⟨i,rfl,rfl⟩⟩

theorem out_step (v : Site j) (i : Fin (n+1)) : C.step (C.out v i) v = child j v i :=
  C.via (.inl ⟨i,rfl,rfl⟩)

theorem outside_bottom (x : free G) (b : Cyclic n) :
    ¬ C.inside (site j [] x) (C.inc (site j [] x) b) := by
  rintro ⟨v,⟨i,hi,_⟩|⟨i,_,he⟩⟩
  · exact C.sep _ b i hi.symm
  · have hw := congrArg (fun v : Site j => v.val.1) he
    simp at hw

variable [MeasurableSingletonClass (List (Fin (n+1)))]

theorem meas_arc (k : Palette n) : MeasurableSet {p : Site j × Site j | C.Arc k p.1 p.2} := by
  simp only [Arc, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    ((C.mout i).comp measurable_fst (measurableSet_singleton k)).inter
      (measurableSet_eq_fun ((measurable_child j i).comp measurable_fst) measurable_snd)

theorem meas_adj (k : Palette n) : MeasurableSet {p : Site j × Site j | C.Adj k p.1 p.2} :=
  (C.meas_arc k).union ((C.meas_arc k).preimage (measurable_snd.prodMk measurable_fst))

theorem inside_meas (k : Palette n) : MeasurableSet {v | C.inside v k} :=
  (Paper7.Bundle.graph _ (C.meas_adj k) (fun _ _ _ h e => h.unique e)).1

theorem step_meas (k : Palette n) : Measurable (C.step k) :=
  (Paper7.Bundle.graph _ (C.meas_adj k) (fun _ _ _ h e => h.unique e)).2 _ (C.travel k)

end Paper7.Layer.Coloring
