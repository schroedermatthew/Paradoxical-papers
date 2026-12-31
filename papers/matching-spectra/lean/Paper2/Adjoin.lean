import Paper2.Reconnection
import Paper2.FiniteAvoidance

/-!
Adjoining the matching of Lemmas 4 and 8. A pair of parallel edges
is a named cycle of length two. For longer cycles we read the directed
edges of the underlying simple graph in order, including the last turn
back to the first edge.
-/

noncomputable section
namespace Paper2.Graph.Named
open Preserving.Extension

variable {V I Q : Type*} [TopologicalSpace V] {G : Presentation V I}
  {A B : Set V} {μ : Set A → Q} {ν : Set B → Q} {f : Preserving μ ν}

/-- The new matching cannot repeat an old edge. Traversing the old
edge and the reverse new edge would be a reduced two-edge cycle. -/
theorem Safe.no_parallel (hf : Safe G f) (a : A) :
    ¬ G.graph.Adj a.val (f.map a).val := by
  rintro ⟨i, hi, he⟩
  let e : Dart G A B := .inl ⟨i, a.val, hi⟩
  let d : Dart G A B := .inr (false, a, f.map a)
  apply hf [e, d]
  · apply (CycleAvoidance.Family.cycle_cons e [d]).mpr
    refine ⟨le_rfl, List.isChain_cons_cons.mpr ⟨?_, List.isChain_pair.mpr ?_⟩⟩
    · exact ⟨he, Option.some_ne_none i⟩
    · exact ⟨rfl, (Option.some_ne_none i).symm⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact True.intro
    · rw [List.mem_singleton.mp ht]
      exact rfl

theorem Safe.no_parallel_exchange (hf : Safe G f) (hd : Disjoint A B)
    {x : V} (hx : x ∈ A ∪ B) : ¬ G.graph.Adj x (exchange f.map x) := by
  rcases hx with hx | hx
  · rw [from_left f.map ⟨x,hx⟩]
    exact hf.no_parallel ⟨x,hx⟩
  · rw [from_right hd f.map ⟨x,hx⟩]
    have hn := hf.no_parallel (f.map.symm ⟨x,hx⟩)
    rw [f.map.apply_symm_apply] at hn
    exact fun h => hn h.symm

private theorem exchange_stays_moves (hd : Disjoint A B) (f : A ≃ₜ B)
    (x : V) (hx : x ∈ A ∪ B) :
    exchange f x ∈ A ∪ B ∧ exchange f x ≠ x := by
  rcases hx with hx | hx
  · rw [from_left f ⟨x,hx⟩]
    have hy := (f ⟨x,hx⟩).property
    exact ⟨Or.inr hy, fun he => Set.disjoint_left.mp hd hx (he ▸ hy)⟩
  · rw [from_right hd f ⟨x,hx⟩]
    have hy := (f.symm ⟨x,hx⟩).property
    exact ⟨Or.inl hy, fun he => Set.disjoint_left.mp hd (he ▸ hy) hx⟩

/-- Keep each old name as `some i`. The new name `none` swaps the two
clopens by the chosen map and its inverse. It fixes their complement. -/
def adjoin (ha : IsClopen A) (hb : IsClopen B) (hd : Disjoint A B) (hf : Safe G f) :
    Presentation V (Option I) where
  active
    | none => A ∪ B
    | some i => G.active i
  clopen
    | none => ha.union hb
    | some i => G.clopen i
  turn
    | none => swapMap ha hb hd f.map
    | some i => G.turn i
  invol
    | none => exchange_invol hd f.map
    | some i => G.invol i
  stays
    | none, x, hx => (exchange_stays_moves hd f.map x hx).1
    | some i, x, hx => G.stays i x hx
  moves
    | none, x, hx => (exchange_stays_moves hd f.map x hx).2
    | some i, x, hx => G.moves i x hx
  unique := by
    intro x i j hi hj he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hf.no_parallel_exchange hd hi ⟨j, hj, he.symm⟩).elim
    | some i =>
      cases j with
      | none => exact (hf.no_parallel_exchange hd hj ⟨i, hi, he⟩).elim
      | some j => exact congrArg some (G.unique x i j hi hj he)

variable (ha : IsClopen A) (hb : IsClopen B) (hd : Disjoint A B) (hf : Safe G f)

@[simp] theorem adjoin_active_some (i : I) :
    (adjoin ha hb hd hf).active (some i) = G.active i := rfl

@[simp] theorem adjoin_turn_some (i : I) :
    (adjoin ha hb hd hf).turn (some i) = G.turn i := rfl

@[simp] theorem adjoin_active_none :
    (adjoin ha hb hd hf).active none = A ∪ B := rfl

@[simp] theorem adjoin_turn_none (x : V) :
    (adjoin ha hb hd hf).turn none x = exchange f.map x := rfl

theorem adjoin_adj {x y : V} :
    (adjoin ha hb hd hf).graph.Adj x y ↔
      G.graph.Adj x y ∨ (x ∈ A ∪ B ∧ exchange f.map x = y) := by
  constructor
  · rintro ⟨_ | i, hi, he⟩
    · exact Or.inr ⟨hi, he⟩
    · exact Or.inl ⟨i, hi, he⟩
  · rintro (⟨i,hi,he⟩ | ⟨hx, he⟩)
    · exact ⟨some i, hi, he⟩
    · exact ⟨none, hx, he⟩

theorem le_adjoin : G.graph ≤ (adjoin ha hb hd hf).graph :=
  fun _ _ h => (adjoin_adj ha hb hd hf).mpr (.inl h)

/-- Exact interpretation of the directed edges present after adjoining. -/
theorem adjoin_adj_iff_dart {x y : V} :
    (adjoin ha hb hd hf).graph.Adj x y ↔
      ∃ e : Dart G A B, (family μ ν step).present f e ∧ src e = x ∧ dst e = y := by
  rw [adjoin_adj]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨hx, rfl⟩)
    · exact ⟨.inl ⟨i, x, hi⟩, trivial, rfl, rfl⟩
    rcases hx with hx | hx
    · let a : A := ⟨x,hx⟩
      exact ⟨.inr (true, a, f.map a), rfl, rfl, (from_left f.map a).symm⟩
    · let b : B := ⟨x,hx⟩
      exact ⟨.inr (false, f.map.symm b, b), f.map.apply_symm_apply b, rfl,
        (from_right hd f.map b).symm⟩
  · rintro ⟨⟨i, u, hu⟩ | ⟨c,a,b⟩, he, rfl, rfl⟩
    · exact Or.inl ⟨i, hu, rfl⟩
    change f.map a = b at he
    subst b
    cases c
    · exact Or.inr ⟨Or.inr (f.map a).property,
        (from_right hd f.map (f.map a)).trans (congrArg Subtype.val (f.map.symm_apply_apply a))⟩
    · exact Or.inr ⟨Or.inl a.property, from_left f.map a⟩

private theorem cycle_of_chain {M E : Type*} {D : CycleAvoidance.Family M E}
    (w : List E) (hw : 2 ≤ w.length)
    (hc : (w ++ [w[0]'(by omega)]).IsChain D.step) : D.Cycle w := by
  cases w with
  | nil => simp at hw
  | cons e w => exact (CycleAvoidance.Family.cycle_cons e w).mpr ⟨hw, hc⟩

/-- A cycle in the simple graph can be read as a cyclically reduced
list of present directed edges. The last and first names differ because
the penultimate vertex of a cycle differs from its second vertex. -/
theorem Safe.acyclic_of_darts {H : SimpleGraph V} (hf : Safe G f) (hd : Disjoint A B)
    (realize : ∀ ⦃x y⦄, H.Adj x y →
      ∃ e : Dart G A B, (family μ ν step).present f e ∧ src e = x ∧ dst e = y) :
    H.IsAcyclic := by
  intro x p hp
  have hn := hp.three_le_length
  choose e present source target using
    fun i : Fin p.length => realize (p.adj_getVert_succ i.isLt)
  have join (i j : Fin p.length) (ht : p.getVert (i.val + 1) = p.getVert j.val)
      (hn : p.getVert i.val ≠ p.getVert (j.val + 1)) : step (e i) (e j) := by
    have hs := (target i).trans (ht.trans (source j).symm)
    refine ⟨hs, fun he => hn ?_⟩
    have hr := must_reverse hd f _ _ (present i) (present j) hs he
    rw [← source i, ← target j, hr, ← reverse_src, reverse_twice _]
  let w := List.ofFn e
  have hl : w.length = p.length := List.length_ofFn
  apply hf w
  · apply cycle_of_chain w (by omega)
    change (w ++ [w[0]'(by omega)]).IsChain step
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [List.getElem_append_left (show i < w.length by omega)]
    by_cases h : i + 1 < w.length
    · rw [List.getElem_append_left h]
      simp only [w, List.getElem_ofFn]
      apply join _ _ rfl
      exact hp.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)
    · have hi' : i + 1 = p.length := by omega
      rw [List.getElem_append_right (show w.length ≤ i + 1 by omega)]
      simp only [show i + 1 - w.length = 0 by omega, List.getElem_cons_zero, w, List.getElem_ofFn]
      apply join
      · change p.getVert (i + 1) = p.getVert 0
        rw [hi', p.getVert_length, p.getVert_zero]
      · change p.getVert i ≠ p.getVert 1
        rw [show i = p.length - 1 by omega]
        exact hp.snd_ne_penultimate.symm
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact present i

/-- Safety already excludes every reduced walk consisting only of old
edges, so no separate forest hypothesis is needed here. -/
theorem adjoin_acyclic : (adjoin ha hb hd hf).graph.IsAcyclic :=
  hf.acyclic_of_darts hd fun _ _ h => (adjoin_adj_iff_dart ha hb hd hf).mp h

theorem adjoin_left (a : A) :
    (adjoin ha hb hd hf).turn none a.val = (f.map a).val :=
  from_left f.map a

theorem adjoin_right (b : B) :
    (adjoin ha hb hd hf).turn none b.val = (f.map.symm b).val :=
  from_right hd f.map b

theorem adjoin_off {x : V} (hx : x ∉ A ∪ B) : (adjoin ha hb hd hf).turn none x = x := by
  have hn : x ∉ A := fun h => hx (Or.inl h)
  have hm : x ∉ B := fun h => hx (Or.inr h)
  simp [exchange, hn, hm]

section Bipartite

variable {H : Graph V I} (safe : Safe (ofGraph H) f)
  (cross : ∀ x : A, (f.map x).val ∈ H.left ↔ x.val ∉ H.left)

/-- When a bipartition is already fixed and each added pair crosses it,
the extension is again a graph in the sense of §1. -/
def adjoinGraph (ha : IsClopen A) (hb : IsClopen B) (hd : Disjoint A B)
    (safe : Safe (ofGraph H) f) (cross : ∀ x : A, (f.map x).val ∈ H.left ↔ x.val ∉ H.left) :
    Graph V (Option I) where
  left := H.left
  left_clopen := H.left_clopen
  active := (adjoin ha hb hd safe).active
  clopen := (adjoin ha hb hd safe).clopen
  turn := (adjoin ha hb hd safe).turn
  invol := (adjoin ha hb hd safe).invol
  stays := (adjoin ha hb hd safe).stays
  unique := (adjoin ha hb hd safe).unique
  changes := by
    intro i x hx
    cases i with
    | some i => exact H.changes i x hx
    | none =>
      rw [adjoin_active_none] at hx
      rcases hx with hx | hx
      · rw [adjoin_left ha hb hd safe ⟨x,hx⟩]
        exact cross ⟨x,hx⟩
      · rw [adjoin_right ha hb hd safe ⟨x,hx⟩]
        have he := cross (f.map.symm ⟨x,hx⟩)
        rw [f.map.apply_symm_apply] at he
        exact (not_iff_comm.mp he.symm).symm

theorem adjoinGraph_acyclic :
    (adjoinGraph ha hb hd safe cross).graph.IsAcyclic := adjoin_acyclic ha hb hd safe

open Classical in
/-- The new name adds exactly one incidence on either clopen and none
elsewhere. This also applies when the old graph has variable degree. -/
theorem adjoinGraph_degree [Fintype I] (x : V) :
    ∑ i, (adjoinGraph ha hb hd safe cross).unitLoad x i =
      (if x ∈ A ∪ B then 1 else 0) + ∑ i, H.unitLoad x i := by
  rw [Fintype.sum_option]
  apply congrArg₂ Nat.add
  · by_cases hx : x ∈ A ∪ B <;> simp [Graph.unitLoad, adjoinGraph, hx]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ H.active i <;> simp [Graph.unitLoad, adjoinGraph, ofGraph, hx]

end Bipartite

end Paper2.Graph.Named
