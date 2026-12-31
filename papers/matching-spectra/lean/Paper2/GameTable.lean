import Paper2.FiniteStars
import Paper2.RootedMenu

/-!
# §§6.1 and 9. Applying Lemma A.3 to the old forests

At a vertex, the displayed colors distinguish all incident edge kinds.
Read the Borel load on those kinds, apply Lemma A.3 once, and write the
resulting values on the original lists. A discarded position contributes zero.
-/

noncomputable section
open Classical
namespace Paper2.Rooted.Menu

variable {S K I : Type} {d k : ℕ}

/-- Lemma A.3 on the marked trees of any rules with the same stars. -/
theorem transport_games {C : Type} (M : FiniteStars S C d) {R : Rules C S d}
    (hR : R = M.rules)
    [Finite S] [Finite C] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (b : S → ℤ) (w : R.Full → C → ℕ)
    (hw : R.graph.Valid w) (hm : Measurable w) (hk : ∀ x i, w x i ≤ k)
    (hb : ∀ x : R.Full, M.obeys (R.star x.val.1) b (w x)) :
    ∃ v : C → ℕ, (∀ i, v i ≤ k) ∧ ∀ s, M.obeys s b v := by
  subst hR
  exact M.integer_edge_games b w hw hm hk hb

variable (N : Menu S K I d) [Finite S] (h : ∀ s, ∃ j, N.live (N.entry s j))

/-- The stars of a menu, on the edge kinds that occur. -/
def stars : FiniteStars S N.tags d where
  side := N.side
  edges s := (Set.toFinite {t | N.rules.has s t}).toFinset
  inhabited s := by
    obtain ⟨j,hj⟩ := h s
    exact ⟨N.tag s j hj, (Set.Finite.mem_toFinset _).mpr ⟨j,rfl⟩⟩
  degree s := by
    rw [← Set.ncard_eq_toFinset_card]
    exact N.rules.bound s
  reciprocal s i hi := by
    obtain ⟨t,_,h₂,h₃,_⟩ := N.extend s i ((Set.Finite.mem_toFinset _).mp hi)
    exact ⟨t,h₃,(Set.Finite.mem_toFinset _).mpr h₂⟩

theorem mem_edges (s : S) (t : N.tags) : t ∈ (stars N h).edges s ↔ N.rules.has s t :=
  Set.Finite.mem_toFinset _

theorem rules_eq : N.rules = (stars N h).rules := by
  have e : N.rules.has = (stars N h).rules.has := by
    funext s t
    exact propext (mem_edges N h s t).symm
  unfold FiniteStars.rules at e ⊢
  unfold Menu.rules at e ⊢
  congr

variable [TopologicalSpace S] [DiscreteTopology S]

/-- A load on the graph colors, read on the edge kinds. -/
def pull (a : N.rules.Full → I → ℕ) (x : N.rules.Full) (t : N.tags) : ℕ :=
  if N.rules.has (N.state x) t then a x (N.color t.val) else 0

omit [Finite S] in
theorem pull_valid {a : N.rules.Full → I → ℕ} (ha : N.graph.Valid a) :
    N.rules.graph.Valid (pull N a) := by
  constructor
  · exact fun x t ht => ite_eq_right ht
  · intro x t ht
    have hn : N.rules.has (N.state (N.rules.move t x)) t := (N.rules.neighbor t x.val.1 ht).1
    change pull N a (N.rules.move t x) t = pull N a x t
    rw [pull,pull,ite_eq_left hn,ite_eq_left (show N.rules.has (N.state x) t from ht)]
    have e := ha.symm x (N.color t.val) ⟨t,ht,rfl⟩
    change a (N.step _ x) _ = _ at e
    rwa [N.step_eq x t ht rfl] at e

theorem pull_sum [Fintype I] {a : N.rules.Full → I → ℕ} (ha : N.graph.Valid a) (x : N.rules.Full) :
    (∑ t : (stars N h).edges (N.state x), (pull N a x t : ℤ)) = ((∑ i, a x i : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  refine Fintype.sum_of_injective (fun t => N.color t.val.val) ?_ _ _ ?_ ?_
  · intro t u e
    exact Subtype.ext (N.unique ((mem_edges N h _ _).mp t.property)
      ((mem_edges N h _ _).mp u.property) e)
  · intro i hi
    rw [ha.off x i, Nat.cast_zero]
    rintro ⟨t,ht,rfl⟩
    exact hi ⟨⟨t,(mem_edges N h _ _).mpr ht⟩,rfl⟩
  · intro t
    rw [pull,ite_eq_left ((mem_edges N h _ _).mp t.property)]

/-- The value of an edge kind, zero for the kinds that occur in no star. -/
def tableValue (v : N.tags → ℕ) (e : K) : ℕ := if he : e ∈ N.tags then v ⟨e,he⟩ else 0

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem value_sum (v : N.tags → ℕ) (s : S) :
    (∑ t : (stars N h).edges s, (v t : ℤ)) = ((∑ j, tableValue N v (N.entry s j) : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  choose p hp using fun t : (stars N h).edges s => (mem_edges N h s t.val).mp t.property
  refine Fintype.sum_of_injective p ?_ _ _ ?_ ?_
  · intro t u e
    exact Subtype.ext (Subtype.ext ((hp t).symm.trans ((congrArg (N.entry s) e).trans (hp u))))
  · intro j hj
    rw [tableValue,dite_eq_right, Nat.cast_zero]
    intro he
    let t : (stars N h).edges s := ⟨⟨_,he⟩,(mem_edges N h _ _).mpr ⟨j,rfl⟩⟩
    refine hj ⟨t,N.distinct s ?_⟩
    have ht := hp t
    rw [← N.agrees s _ (ht.symm ▸ he.1),ht,N.agrees s j he.1]
  · intro t
    rw [tableValue,hp t,dite_eq_left t.val.property]

variable [MeasurableSpace S] [BorelSpace S] [Fintype I]

include h in
/-- §§6.1 and 9. One value for every kind, with the required lower or upper bound
on every ordered list. The bound at the other end controls each individual load. -/
theorem integer_values {a : N.rules.Full → I → ℕ} (ha : N.graph.Capacity N.graph.left a k)
    (hm : Measurable a) : ∃ v : K → ℕ, (∀ e, e ∉ N.tags → v e = 0) ∧ (∀ e, v e ≤ k) ∧
      ∀ s, (N.side s = false → k ≤ ∑ j, v (N.entry s j)) ∧
        (N.side s = true → ∑ j, v (N.entry s j) ≤ k) := by
  have right {x : N.rules.Full} (hx : x ∉ N.graph.left) (i : I) : a x i ≤ k :=
    (Finset.single_le_sum (f := a x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (ha.target x hx)
  have small (x : N.rules.Full) (i : I) : a x i ≤ k := by
    by_cases hi : x ∈ N.graph.active i
    · by_cases hx : x ∈ N.graph.left
      · rw [← ha.symm x i hi]
        exact right (fun he => (N.graph.changes i x hi).mp he hx) i
      · exact right hx i
    · rw [ha.off x i hi]
      exact Nat.zero_le _
  have hv := ha.toValid
  obtain ⟨v,hk,hs⟩ := transport_games (k := k) (stars N h) (rules_eq N h)
    (fun _ => (k : ℤ)) (pull N a)
    (pull_valid N hv)
    (measurable_pi_iff.mpr fun t => Measurable.ite
      (N.rules.graph.clopen t).2.measurableSet ((measurable_pi_apply _).comp hm) measurable_const)
    (fun x t => by
      unfold pull
      split
      · exact small x _
      · exact Nat.zero_le _)
    (fun x => by
      constructor
      · intro hx
        refine le_of_le_of_eq ?_ (pull_sum N h hv x).symm
        change ((k : ℕ) : ℤ) ≤ _
        exact_mod_cast ha.source x hx
      · intro hx
        refine le_of_eq_of_le (pull_sum N h hv x) ?_
        change _ ≤ ((k : ℕ) : ℤ)
        exact_mod_cast ha.target x (fun hl => by
          have hl' : N.side (N.state x) = false := hl
          have hx' : N.side (N.state x) = true := hx
          rw [hl'] at hx'
          cases hx'))
  refine ⟨tableValue N v,fun e he => dite_eq_right he,fun e => ?_,fun s => ⟨fun h₀ => ?_,fun h₁ => ?_⟩⟩
  · unfold tableValue
    split
    · exact hk _
    · exact Nat.zero_le _
  · have := (hs s).1 h₀
    rw [value_sum N h v s] at this
    change ((k : ℕ) : ℤ) ≤ _ at this
    exact_mod_cast this
  · have := (hs s).2 h₁
    rw [value_sum N h v s] at this
    change _ ≤ ((k : ℕ) : ℤ) at this
    exact_mod_cast this

end Paper2.Rooted.Menu
