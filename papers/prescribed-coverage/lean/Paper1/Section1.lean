import Paper1.Split
import Paper1.TheoremC

/-!
# Paper 1: the remarks of Section 1

* Section 1.1: a test may always use **all** finite odd components (`T_one_iff_allOdd`, `T_iff_allOdd`), and the
  test in Figure 1 (`figure1`).
* Section 1.3: words of signed labels are partial homeomorphisms with clopen domains and ranges
  (`isClopen_wordMap`), a clopen matching is the same as a locally constant signed choice
  (`ClopenMatchingOn.exists_choice`, `IsSignedChoice.clopenMatchingOn`), and a walk can return only at a
  limit point (`walk_example`).
* Section 4.1: the list of the words that are defined at a point is finite and locally constant
  (`wordsAt_locally_constant`).
-/

namespace Paper1

open Topology

/-! ### All odd components (Section 1.1) -/

section Components

variable {V : Type*} {G : SimpleGraph V}

/-- `C` is the set of **all** finite odd components of `G - S`. -/
def IsAllOdd (G : SimpleGraph V) (S : Finset V) (C : Finset (Finset V)) : Prop :=
  ∀ c, c ∈ C ↔ IsOddComp G Set.univ S c

/-- Under Tutte's condition there are only finitely many finite odd components of `G - S`, since
otherwise one could select `|S| + 1` of them. -/
theorem exists_isAllOdd (h : Tutte G Set.univ) (S : Finset V) : ∃ C, IsAllOdd G S C := by
  have hfin : {c | IsOddComp G Set.univ S c}.Finite := by
    by_contra hinf
    obtain ⟨C, hC, hCc⟩ := Set.Infinite.exists_subset_card_eq hinf (S.card + 1)
    have h1 := h S C (fun _ _ => Set.mem_univ _) fun c hc => hC (Finset.mem_coe.2 hc)
    omega
  exact ⟨hfin.toFinset, fun c => hfin.mem_toFinset⟩

/-- **The displayed form of `T(e,1)` in Section 1.1**: `|S| ≥ o(S) + e |Ŝ|` for every finite set `S`,
where `o(S)` counts all finite odd components of `G - S`, and `Ŝ` is their union together with `S`. -/
theorem T_one_iff_allOdd {e : ℝ} (he : 0 ≤ e) : T G e 1 ↔
    ∀ S : Finset V, ∃ C, IsAllOdd G S C ∧ (C.card : ℝ) + e * (testSet S C).card ≤ S.card := by
  rw [T_iff, cutoffMargin_one_iff he]
  constructor
  · intro h S
    obtain ⟨C, hC⟩ := exists_isAllOdd (h.tutte he) S
    refine ⟨C, hC, ?_⟩
    have h1 := h S C (fun _ _ => Set.mem_univ _) fun c hc => (hC c).1 hc
    rw [card_testSet fun c hc => (hC c).1 hc]
    linarith
  · intro h S C' _ hC'
    obtain ⟨C, hC, h1⟩ := h S
    have hsub : C' ⊆ C := fun c hc => (hC c).2 (hC' c hc)
    rw [card_testSet fun c hc => (hC c).1 hc] at h1
    have h2 : (C'.card : ℝ) ≤ C.card := by exact_mod_cast Finset.card_le_card hsub
    have h3 : ∑ c ∈ C', (c.card : ℝ) ≤ ∑ c ∈ C, (c.card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h3 he
    linarith

/-- Two connected sets of vertices that are joined by an edge have a connected union. -/
theorem connected_union_of_adj {A B : Set V} (hA : (G.induce A).Connected)
    (hB : (G.induce B).Connected) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    (G.induce (A ∪ B)).Connected := by
  have h1 : (G.induce (A ∪ {a, b})).Connected := SimpleGraph.induce_union_connected
    hA.preconnected (SimpleGraph.induce_pair_connected_of_adj hab).preconnected ⟨a, ha, by simp⟩
  have h2 : (G.induce (A ∪ {a, b} ∪ B)).Connected := SimpleGraph.induce_union_connected
    h1.preconnected hB.preconnected ⟨b, Or.inr (by simp), hb⟩
  have h3 : A ∪ {a, b} ∪ B = A ∪ B := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((h | rfl | rfl) | h)
      exacts [Or.inl h, Or.inl ha, Or.inr hb, Or.inr h]
    · rintro (h | h)
      exacts [Or.inl (Or.inl h), Or.inr h]
  rwa [h3] at h2

/-- A finite odd component of `G - S` has a neighbor in `S`. Otherwise it would be a component of `G`,
which Tutte's condition for the empty cut excludes. -/
theorem IsOddComp.exists_adj (h : Tutte G Set.univ) {S c : Finset V}
    (hc : IsOddComp G Set.univ S c) : ∃ s ∈ S, ∃ x ∈ c, G.Adj s x := by
  by_contra hno
  have h1 := h ∅ {c} (by simp) (by
    intro d hd
    rw [Finset.mem_singleton.1 hd]
    exact ⟨hc.odd, hc.sub, fun x _ => Finset.notMem_empty x, hc.conn, fun x hx y hy hxy =>
      (hc.closed x hx y hy hxy).elim Or.inl fun hyS => absurd ⟨y, hyS, x, hx, hxy.symm⟩ hno⟩)
  simp at h1

/-- **The remark on larger cutoffs** (end of Section 1.1). For `T(e,t)` it is enough to know Tutte's
condition, and the proportional bound for those connected tests that use all finite odd components. An
omitted component touches the cut, so adding it keeps the test connected and makes the bound
stronger. -/
theorem T_iff_allOdd {e : ℝ} (he : 0 ≤ e) {t : ℕ} : T G e t ↔ Tutte G Set.univ ∧
    ∀ S C, IsAllOdd G S C → (G.induce (testSet S C : Set V)).Connected → t ≤ (testSet S C).card →
      e * (testSet S C).card ≤ (S.card : ℝ) - C.card := by
  classical
  constructor
  · intro h
    exact ⟨(T_iff.1 h).tutte, fun S C hC h1 h2 => (h S C fun c hc => (hC c).1 hc).2 h1 h2⟩
  · rintro ⟨hT, h⟩ S C' hC'
    refine ⟨hT S C' (fun _ _ => Set.mem_univ _) hC', fun hconn ht => ?_⟩
    obtain ⟨C, hC⟩ := exists_isAllOdd hT S
    have hsub : C' ⊆ C := fun c hc => (hC c).2 (hC' c hc)
    -- adding components keeps the test connected
    have key : ∀ D : Finset (Finset V), (∀ c ∈ D, IsOddComp G Set.univ S c) →
        (G.induce ((testSet S C' : Set V) ∪ {x | ∃ c ∈ D, x ∈ c})).Connected := by
      intro D
      induction D using Finset.induction_on with
      | empty =>
        intro _
        have h1 : (testSet S C' : Set V) ∪ {x | ∃ c ∈ (∅ : Finset (Finset V)), x ∈ c} =
            testSet S C' := by
          ext x
          simp
        rw [h1]
        exact hconn
      | insert c D _ ih =>
        intro hD
        have hc := hD c (Finset.mem_insert_self c D)
        obtain ⟨s, hs, x, hx, hsx⟩ := hc.exists_adj hT
        have h1 := connected_union_of_adj (ih fun d hd => hD d (Finset.mem_insert_of_mem hd)) hc.conn
          (Or.inl (Finset.mem_coe.2 (mem_testSet.2 (Or.inl hs)))) (Finset.mem_coe.2 hx) hsx
        have h2 : (testSet S C' : Set V) ∪ {x | ∃ d ∈ insert c D, x ∈ d} =
            (testSet S C' : Set V) ∪ {x | ∃ d ∈ D, x ∈ d} ∪ c := by
          ext y
          simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_coe]
          constructor
          · rintro (h | ⟨d, rfl | hd, hy⟩)
            exacts [Or.inl (Or.inl h), Or.inr hy, Or.inl (Or.inr ⟨d, hd, hy⟩)]
          · rintro ((h | ⟨d, hd, hy⟩) | hy)
            exacts [Or.inl h, Or.inr ⟨d, Or.inr hd, hy⟩, Or.inr ⟨c, Or.inl rfl, hy⟩]
        rw [h2]
        exact h1
    have hset : (testSet S C : Set V) = (testSet S C' : Set V) ∪ {x | ∃ c ∈ C, x ∈ c} := by
      ext x
      simp only [Finset.mem_coe, mem_testSet, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (h | h)
        exacts [Or.inl (Or.inl h), Or.inr h]
      · rintro ((h | ⟨c, hc, hx⟩) | h)
        exacts [Or.inl h, Or.inr ⟨c, hsub hc, hx⟩, Or.inr h]
    have hle : (testSet S C').card ≤ (testSet S C).card := Finset.card_le_card fun x hx => by
      have h1 : x ∈ (testSet S C : Set V) := by
        rw [hset]
        exact Or.inl (Finset.mem_coe.2 hx)
      exact Finset.mem_coe.1 h1
    have h1 := h S C hC (by rw [hset]; exact key C fun c hc => (hC c).1 hc) (ht.trans hle)
    have h2 : (C'.card : ℝ) ≤ C.card := by exact_mod_cast Finset.card_le_card hsub
    have h3 : ((testSet S C').card : ℝ) ≤ (testSet S C).card := by exact_mod_cast hle
    have h4 := mul_le_mul_of_nonneg_left h3 he
    linarith

end Components

/-! ### Figure 1 -/

section Figure1

/-- **The graph of Figure 1**, with numbers for the vertices. The triangle is `0, 1, 2`, the two deleted vertices
are `3` and `4`, the edge below `3` is `{5, 6}`, and the ray below `4` consists of the numbers from `7` on. -/
def figure1Graph : SimpleGraph ℕ := SimpleGraph.fromRel fun x y =>
  (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ (y = 2 ∨ y = 3)) ∨ (x = 2 ∧ y = 4) ∨ (x = 3 ∧ y = 5) ∨
    (x = 5 ∧ y = 6) ∨ (x = 4 ∧ y = 7) ∨ (7 ≤ x ∧ y = x + 1)

theorem figure1Graph_adj {x y : ℕ} : figure1Graph.Adj x y ↔ x ≠ y ∧
    (((x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ (y = 2 ∨ y = 3)) ∨ (x = 2 ∧ y = 4) ∨ (x = 3 ∧ y = 5) ∨
      (x = 5 ∧ y = 6) ∨ (x = 4 ∧ y = 7) ∨ (7 ≤ x ∧ y = x + 1)) ∨
    ((y = 0 ∧ (x = 1 ∨ x = 2)) ∨ (y = 1 ∧ (x = 2 ∨ x = 3)) ∨ (y = 2 ∧ x = 4) ∨ (y = 3 ∧ x = 5) ∨
      (y = 5 ∧ x = 6) ∨ (y = 4 ∧ x = 7) ∨ (7 ≤ y ∧ x = y + 1))) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle, the edge and the ray are numbered `0`, `1`, `2`. -/
def figure1Part (x : ℕ) : Fin 3 := if x ≤ 2 then 0 else if x ≤ 6 then 1 else 2

/-- The three first vertices: `0`, `5` and `7`. -/
def figure1First : Fin 3 → ℕ := ![0, 5, 7]

/-- Each remaining vertex can be reached from the first vertex of its part without the deleted vertices. -/
theorem figure1_reachable (x : ({3, 4}ᶜ : Set ℕ)) (h : figure1First (figure1Part x) ∈ ({3, 4}ᶜ : Set ℕ)) :
    (figure1Graph.induce ({3, 4}ᶜ : Set ℕ)).Reachable ⟨_, h⟩ x := by
  obtain ⟨x, hx⟩ := x
  have step : ∀ (u v : ℕ) (hu : u ∈ ({3, 4}ᶜ : Set ℕ)) (hv : v ∈ ({3, 4}ᶜ : Set ℕ)), figure1Graph.Adj u v →
      (figure1Graph.induce ({3, 4}ᶜ : Set ℕ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := fun u v hu hv huv =>
    SimpleGraph.Adj.reachable (G := figure1Graph.induce ({3, 4}ᶜ : Set ℕ)) huv
  have hx' : x ≠ 3 ∧ x ≠ 4 := by simpa using hx
  by_cases h7 : 7 ≤ x
  · -- along the ray
    have hp : figure1First (figure1Part x) = 7 := by
      have h1 : figure1Part x = 2 := by simp only [figure1Part]; split_ifs <;> omega
      rw [h1]
      rfl
    have key : ∀ n, ∀ hn : 7 + n ∈ ({3, 4}ᶜ : Set ℕ), ∀ h0 : 7 ∈ ({3, 4}ᶜ : Set ℕ),
        (figure1Graph.induce ({3, 4}ᶜ : Set ℕ)).Reachable ⟨7, h0⟩ ⟨7 + n, hn⟩ := by
      intro n
      induction n with
      | zero => exact fun _ _ => SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro hn h0
        have h1 : 7 + n ∈ ({3, 4}ᶜ : Set ℕ) := by simp; omega
        exact (ih h1 h0).trans (step (7 + n) (7 + (n + 1)) h1 hn (figure1Graph_adj.2 (by omega)))
    obtain ⟨n, rfl⟩ : ∃ n, x = 7 + n := ⟨x - 7, by omega⟩
    simp only [hp]
    exact key n hx _
  · have h1 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 5 ∨ x = 6 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact step _ _ _ _ (figure1Graph_adj.2 (by simp [figure1Part, figure1First]))
    · exact step _ _ _ _ (figure1Graph_adj.2 (by simp [figure1Part, figure1First]))
    · exact SimpleGraph.Reachable.refl _
    · exact step _ _ _ _ (figure1Graph_adj.2 (by simp [figure1Part, figure1First]))

/-- **Figure 1, the components.** Deleting the two vertices leaves three components. -/
theorem figure1_components :
    Nat.card (figure1Graph.induce ({3, 4}ᶜ : Set ℕ)).ConnectedComponent = 3 := by
  have hpart : ∀ u v : ({3, 4}ᶜ : Set ℕ), figure1Graph.Adj u v → figure1Part u = figure1Part v := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    have hu' : u ≠ 3 ∧ u ≠ 4 := by simpa using hu
    have hv' : v ≠ 3 ∧ v ≠ 4 := by simpa using hv
    have h1 := figure1Graph_adj.1 (show figure1Graph.Adj u v from huv)
    simp only [figure1Part]
    split_ifs <;> first | rfl | omega
  have hwalk : ∀ u v : ({3, 4}ᶜ : Set ℕ), (figure1Graph.induce ({3, 4}ᶜ : Set ℕ)).Walk u v →
      figure1Part u = figure1Part v := by
    intro u v w
    induction w with
    | nil => rfl
    | cons huv _ ih => exact (hpart _ _ huv).trans ih
  let f : (figure1Graph.induce ({3, 4}ᶜ : Set ℕ)).ConnectedComponent → Fin 3 :=
    SimpleGraph.ConnectedComponent.lift (fun u => figure1Part u) fun u v w _ => hwalk u v w
  have hfirst : ∀ i, figure1First i ∈ ({3, 4}ᶜ : Set ℕ) := by
    intro i
    fin_cases i <;> simp [figure1First]
  have hf : Function.Bijective f := by
    constructor
    · intro A B
      refine SimpleGraph.ConnectedComponent.ind₂ (fun u v h => ?_) A B
      have h : figure1Part u = figure1Part v := h
      refine SimpleGraph.ConnectedComponent.sound ?_
      refine ((figure1_reachable u (hfirst _)).symm.trans ?_).trans (figure1_reachable v (hfirst _))
      simp only [h]
      exact SimpleGraph.Reachable.refl _
    · intro i
      refine ⟨SimpleGraph.connectedComponentMk _ ⟨figure1First i, hfirst i⟩, ?_⟩
      change figure1Part (figure1First i) = i
      fin_cases i <;> rfl
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Figure 1, the test.** The triangle is the only finite odd component. So the test has the surplus
`|S| - |𝒞| = 1` and the size `|F| = 5`, and it allows a proportional surplus of at most `1 / 5`. -/
theorem figure1 : IsAllOdd figure1Graph {3, 4} {{0, 1, 2}} ∧ (testSet {3, 4} {{0, 1, 2}}).card = 5 ∧
    ∀ e, T figure1Graph e 1 → e ≤ 1 / 5 := by
  have htri : IsOddComp figure1Graph Set.univ {3, 4} {0, 1, 2} := by
    refine ⟨by decide, fun _ _ => Set.mem_univ _, by decide, ?_, fun x hx y _ hxy => ?_⟩
    · refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, by simp⟩, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using hx
      rcases hx' with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (G := figure1Graph.induce _)
          (show figure1Graph.Adj 0 1 from figure1Graph_adj.2 (by omega))
      · exact SimpleGraph.Adj.reachable (G := figure1Graph.induce _)
          (show figure1Graph.Adj 0 2 from figure1Graph_adj.2 (by omega))
    · have h1 := figure1Graph_adj.1 hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      omega
  have hall : IsAllOdd figure1Graph {3, 4} {{0, 1, 2}} := by
    intro c
    rw [Finset.mem_singleton]
    refine ⟨fun h => h ▸ htri, fun hc => ?_⟩
    have hS : ∀ x ∈ c, x ≠ 3 ∧ x ≠ 4 := fun x hx => by simpa using hc.disj x hx
    have hstep : ∀ x ∈ c, ∀ y, figure1Graph.Adj x y → y ∈ c ∨ y = 3 ∨ y = 4 := fun x hx y hxy => by
      simpa using hc.closed x hx y (Set.mem_univ _) hxy
    -- the largest vertex is not on the ray
    obtain ⟨m, hm, hmax⟩ := c.exists_max_image id hc.nonempty
    have h7 : m < 7 := by
      by_contra h
      rcases hstep m hm (m + 1) (figure1Graph_adj.2 (by omega)) with h1 | h1 | h1
      · have h2 : m + 1 ≤ m := hmax _ h1
        omega
      · omega
      · omega
    have hle : ∀ x ∈ c, x < 7 := fun x hx => lt_of_le_of_lt (hmax x hx) h7
    by_cases h : ∃ x ∈ c, x ≤ 2
    · obtain ⟨x, hx, hx2⟩ := h
      exact hc.eq_of_mem htri hx (by simp; omega)
    · -- otherwise both vertices of the edge belong to it, and nothing else
      push Not at h
      have h56 : ∀ x ∈ c, x = 5 ∨ x = 6 := fun x hx => by
        have h1 := h x hx
        have h2 := hS x hx
        have h3 := hle x hx
        omega
      have h5 : (5 : ℕ) ∈ c := by
        rcases h56 m hm with rfl | rfl
        · exact hm
        · rcases hstep 6 hm 5 (figure1Graph_adj.2 (by omega)) with h1 | h1 | h1
          exacts [h1, absurd h1 (by omega), absurd h1 (by omega)]
      have h6 : (6 : ℕ) ∈ c := by
        rcases hstep 5 h5 6 (figure1Graph_adj.2 (by omega)) with h1 | h1 | h1
        exacts [h1, absurd h1 (by omega), absurd h1 (by omega)]
      have h1 : c = {5, 6} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨h56 x, ?_⟩
        rintro (rfl | rfl)
        exacts [h5, h6]
      have h2 := hc.odd
      rw [h1] at h2
      exact absurd h2 (by decide)
  refine ⟨hall, ?_, fun e he => ?_⟩
  · have h1 := card_testSet (G := figure1Graph) (W := Set.univ) (S := {3, 4}) (C := {{0, 1, 2}})
      fun c hc => (hall c).1 hc
    rw [Finset.sum_singleton, show ({3, 4} : Finset ℕ).card = 2 from rfl,
      show ({0, 1, 2} : Finset ℕ).card = 3 from rfl] at h1
    norm_num at h1
    exact_mod_cast h1
  · by_contra hlt
    push Not at hlt
    have h1 := (cutoffMargin_one_iff (by linarith)).1 (T_iff.1 he) {3, 4} {{0, 1, 2}}
      (fun _ _ => Set.mem_univ _) fun c hc => (hall c).1 hc
    rw [Finset.sum_singleton, Finset.card_singleton, show ({3, 4} : Finset ℕ).card = 2 from rfl,
      show ({0, 1, 2} : Finset ℕ).card = 3 from rfl] at h1
    push_cast at h1
    linarith

end Figure1

/-! ### Words (Sections 1.3 and 4.1) -/

section Words

variable {V ι : Type*} [TopologicalSpace V]

/-- First `f`, then `g`, wherever both steps are defined. -/
def followedBy (f g : PartialHomeomorph V V) : PartialHomeomorph V V where
  toPartialEquiv := f.toPartialEquiv.trans g.toPartialEquiv
  continuousOn_toFun := g.continuousOn.comp (f.continuousOn.mono fun _ h => h.1) fun _ h => h.2
  continuousOn_invFun :=
    f.continuousOn_symm.comp (g.continuousOn_symm.mono fun _ h => h.1) fun _ h => h.2

/-- The map of one signed label: `h i` for `i⁺`, and its inverse for `i⁻`. -/
def instruction (h : ι → PartialHomeomorph V V) : ι × Bool → PartialHomeomorph V V
  | (i, true) => h i
  | (i, false) => (h i).symm

theorem instruction_source (h : ι → PartialHomeomorph V V) (s : ι × Bool) :
    (instruction h s).source = signedDom h s := by
  obtain ⟨i, _ | _⟩ := s <;> rfl

theorem instruction_target (h : ι → PartialHomeomorph V V) (s : ι × Bool) :
    (instruction h s).target = signedDom h (s.1, !s.2) := by
  obtain ⟨i, _ | _⟩ := s <;> rfl

theorem instruction_symm (h : ι → PartialHomeomorph V V) (s : ι × Bool) :
    instruction h (s.1, !s.2) = (instruction h s).symm := by
  obtain ⟨i, _ | _⟩ := s <;> rfl

/-- Under (LS) the domains and the ranges of the labels are clopen. -/
theorem isClopen_signedDom {h : ι → PartialHomeomorph V V} (hLS : LS h) (s : ι × Bool) :
    IsClopen (signedDom h s) := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [(hLS v).2] with u hu
    exact fun h' => hv ((Set.ext_iff.1 hu s).1 h')
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [(hLS v).2] with u hu
    exact (Set.ext_iff.1 hu s).2 hv

/-- **A word** (Section 1.3): a finite sequence of signed labels, followed in order wherever they are
defined. The empty word is the identity. -/
def wordMap (h : ι → PartialHomeomorph V V) : List (ι × Bool) → PartialHomeomorph V V
  | [] => (Homeomorph.refl V).toPartialHomeomorph
  | s :: w => followedBy (instruction h s) (wordMap h w)

/-- **Every word is a homeomorphism between clopen sets** (Section 1.3). -/
theorem isClopen_wordMap {h : ι → PartialHomeomorph V V} (hLS : LS h) :
    ∀ w, IsClopen (wordMap h w).source ∧ IsClopen (wordMap h w).target
  | [] => ⟨isClopen_univ, isClopen_univ⟩
  | s :: w => by
    obtain ⟨h1, h2⟩ := isClopen_wordMap hLS w
    have h3 : IsClopen (instruction h s).source := by
      rw [instruction_source]
      exact isClopen_signedDom hLS s
    have h4 : IsClopen (instruction h s).target := by
      rw [instruction_target]
      exact isClopen_signedDom hLS _
    exact ⟨⟨(instruction h s).continuousOn.preimage_isClosed_of_isClosed h3.1 h1.1,
        (instruction h s).continuousOn.isOpen_inter_preimage h3.2 h1.2⟩,
      ⟨(wordMap h w).continuousOn_symm.preimage_isClosed_of_isClosed h2.1 h4.1,
        (wordMap h w).continuousOn_symm.isOpen_inter_preimage h2.2 h4.2⟩⟩

/-- The words of length at most `n` that are defined at `v`. -/
def wordsAt (h : ι → PartialHomeomorph V V) (n : ℕ) (v : V) : Set (List (ι × Bool)) :=
  {w | w.length ≤ n ∧ v ∈ (wordMap h w).source}

theorem nil_mem_wordsAt (h : ι → PartialHomeomorph V V) (n : ℕ) (v : V) : [] ∈ wordsAt h n v :=
  ⟨Nat.zero_le n, Set.mem_univ v⟩

theorem cons_mem_wordsAt {h : ι → PartialHomeomorph V V} {n : ℕ} {v : V} {s : ι × Bool}
    {w : List (ι × Bool)} :
    s :: w ∈ wordsAt h (n + 1) v ↔ v ∈ signedDom h s ∧ w ∈ wordsAt h n (instruction h s v) := by
  rw [← instruction_source]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, Nat.le_of_succ_le_succ h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨Nat.succ_le_succ h1, h2, h3⟩

/-- **The list of defined words** (Section 4.1). At each point the list of the words of length at most
`n` that are defined there is finite and locally constant. -/
theorem wordsAt_locally_constant {h : ι → PartialHomeomorph V V} (hLS : LS h) :
    ∀ (n : ℕ) (v : V), (wordsAt h n v).Finite ∧ ∀ᶠ u in 𝓝 v, wordsAt h n u = wordsAt h n v := by
  intro n
  induction n with
  | zero =>
    have h1 : ∀ v, wordsAt h 0 v = {[]} := fun v => by
      ext w
      constructor
      · rintro ⟨h1, _⟩
        exact List.length_eq_zero_iff.1 (Nat.le_zero.1 h1)
      · rintro rfl
        exact nil_mem_wordsAt h 0 v
    intro v
    refine ⟨by rw [h1]; exact Set.finite_singleton _, Filter.Eventually.of_forall fun u => ?_⟩
    rw [h1, h1]
  | succ n ih =>
    intro v
    constructor
    · refine ((Set.finite_singleton ([] : List (ι × Bool))).union ((hLS v).1.biUnion fun s _ =>
        (ih (instruction h s v)).1.image (List.cons s))).subset ?_
      rintro (_ | ⟨s, w⟩) hw
      · exact Or.inl rfl
      · obtain ⟨h1, h2⟩ := cons_mem_wordsAt.1 hw
        exact Or.inr (Set.mem_biUnion h1 ⟨w, h2, rfl⟩)
    · have h1 : ∀ᶠ u in 𝓝 v, ∀ s ∈ {s | v ∈ signedDom h s},
          wordsAt h n (instruction h s u) = wordsAt h n (instruction h s v) := by
        refine (hLS v).1.eventually_all.2 fun s hs => ?_
        have h2 : (instruction h s).source ∈ 𝓝 v := by
          rw [instruction_source]
          exact (isClopen_signedDom hLS s).2.mem_nhds hs
        exact ((instruction h s).continuousOn.continuousAt h2).eventually (ih _).2
      filter_upwards [(hLS v).2, h1] with u hu hu'
      ext w
      rcases w with _ | ⟨s, w⟩
      · exact iff_of_true (nil_mem_wordsAt h _ u) (nil_mem_wordsAt h _ v)
      · rw [cons_mem_wordsAt, cons_mem_wordsAt]
        constructor
        · rintro ⟨h3, h4⟩
          have h5 := (Set.ext_iff.1 hu s).1 h3
          exact ⟨h5, hu' s h5 ▸ h4⟩
        · rintro ⟨h3, h4⟩
          exact ⟨(Set.ext_iff.1 hu s).2 h3, (hu' s h3).symm ▸ h4⟩

end Words

/-! ### Two descriptions of a clopen matching (Section 1.3) -/

section Choices

variable {V ι : Type*} [TopologicalSpace V] {h : ι → PartialHomeomorph V V} {U : Set V}

/-- **Locally constant signed choices on `U`** (Section 1.3). Each point of `U` chooses a signed label
that is present there. Its partner lies in `U` and chooses the inverse label. -/
structure IsSignedChoice (h : ι → PartialHomeomorph V V) (U : Set V) (c : U → ι × Bool) : Prop where
  dom : ∀ v : U, (v : V) ∈ (instruction h (c v)).source
  mem : ∀ v : U, instruction h (c v) v ∈ U
  inv : ∀ v : U, c ⟨instruction h (c v) v, mem v⟩ = ((c v).1, !(c v).2)
  loc : IsLocallyConstant c

/-- **From the partition to the choices.** On `P i` choose `i⁺`, and on `h i (P i)` choose `i⁻`. -/
theorem ClopenMatchingOn.exists_choice {P : ι → Set V} (H : ClopenMatchingOn h U P) :
    ∃ c : U → ι × Bool, IsSignedChoice h U c ∧ ∀ s (v : U), c v = s ↔ (v : V) ∈ piece h P s := by
  choose c hc hcu using fun v : U => H.unique v v.2
  have hiff : ∀ s (v : U), c v = s ↔ (v : V) ∈ piece h P s := fun s v =>
    ⟨fun e => e ▸ hc v, fun hv => (hcu v s hv).symm⟩
  -- the partner of a point of one piece lies in the piece with the other sign
  have hstep : ∀ s v, v ∈ piece h P s →
      v ∈ (instruction h s).source ∧ instruction h s v ∈ piece h P (s.1, !s.2) := by
    rintro ⟨i, _ | _⟩ v hv
    · obtain ⟨u, hu, rfl⟩ := hv
      refine ⟨(h i).map_source (H.dom i hu), ?_⟩
      change (h i).symm (h i u) ∈ P i
      rwa [(h i).left_inv (H.dom i hu)]
    · exact ⟨H.dom i hv, v, hv, rfl⟩
  refine ⟨c, ⟨fun v => (hstep _ v (hc v)).1, fun v => H.sub _ (hstep _ v (hc v)).2,
    fun v => (hiff _ _).2 (hstep _ v (hc v)).2, ?_⟩, hiff⟩
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun s => ?_
  have e : c ⁻¹' {s} = Subtype.val ⁻¹' piece h P s := by
    ext v
    exact hiff s v
  rw [e]
  exact (H.clopen s).2

/-- **From the choices to the partition.** Take for `P i` the points that choose `i⁺`. -/
theorem IsSignedChoice.clopenMatchingOn {c : U → ι × Bool} (hc : IsSignedChoice h U c) :
    ClopenMatchingOn h U fun i => {v | ∃ hv : v ∈ U, c ⟨v, hv⟩ = (i, true)} := by
  have hpiece : ∀ s v, v ∈ piece h (fun i => {v | ∃ hv : v ∈ U, c ⟨v, hv⟩ = (i, true)}) s ↔
      ∃ hv : v ∈ U, c ⟨v, hv⟩ = s := by
    rintro ⟨i, _ | _⟩ v
    · constructor
      · rintro ⟨u, ⟨hu, hcu⟩, rfl⟩
        have h1 := hc.inv ⟨u, hu⟩
        have h2 := hc.mem ⟨u, hu⟩
        simp only [hcu] at h1 h2
        exact ⟨h2, h1⟩
      · rintro ⟨hv, hcv⟩
        have h1 := hc.inv ⟨v, hv⟩
        have h2 := hc.mem ⟨v, hv⟩
        have h3 := hc.dom ⟨v, hv⟩
        simp only [hcv] at h1 h2 h3
        exact ⟨(h i).symm v, ⟨h2, h1⟩, (h i).right_inv h3⟩
    · exact Iff.rfl
  refine ⟨?_, fun s v hv => ((hpiece s v).1 hv).1, fun s => ?_, fun v hv =>
    ⟨c ⟨v, hv⟩, (hpiece _ v).2 ⟨hv, rfl⟩, fun s hs => ((hpiece s v).1 hs).2.symm⟩⟩
  · rintro i v ⟨hv, hcv⟩
    have h1 := hc.dom ⟨v, hv⟩
    simp only [hcv] at h1
    exact h1
  · have e : (Subtype.val ⁻¹' piece h (fun i => {v | ∃ hv : v ∈ U, c ⟨v, hv⟩ = (i, true)}) s :
        Set U) = {v : U | c v = s} := by
      ext v
      exact ⟨fun hv => ((hpiece s v).1 hv).2, fun hv => (hpiece s v).2 ⟨v.2, hv⟩⟩
    rw [e]
    exact hc.loc.isClopen_fiber s

/-- **The partner map** (Section 1.3) is a homeomorphism of `U` onto itself, it undoes itself, and it has
no fixed point. -/
theorem IsSignedChoice.exists_involution (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x)
    {c : U → ι × Bool} (hc : IsSignedChoice h U c) :
    ∃ f : U ≃ₜ U, (∀ v, ((f v : U) : V) = instruction h (c v) v) ∧ (∀ v, f (f v) = v) ∧
      ∀ v, f v ≠ v := by
  let f : U → U := fun v => ⟨instruction h (c v) v, hc.mem v⟩
  have hff : ∀ v, f (f v) = v := fun v => by
    refine Subtype.ext ?_
    change instruction h (c (f v)) (instruction h (c v) v) = v
    have h1 : c (f v) = ((c v).1, !(c v).2) := hc.inv v
    rw [h1, instruction_symm]
    exact (instruction h (c v)).left_inv (hc.dom v)
  have hcont : Continuous f := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun v => ?_) _
    have h1 : {u : U | c u = c v} ∈ 𝓝 v := (hc.loc.isOpen_fiber (c v)).mem_nhds rfl
    have h2 : ContinuousOn (fun u : U => instruction h (c v) u) {u : U | c u = c v} := by
      refine (instruction h (c v)).continuousOn.comp continuous_subtype_val.continuousOn ?_
      intro u hu
      have h3 := hc.dom u
      rwa [show c u = c v from hu] at h3
    refine (h2.continuousAt h1).congr ?_
    filter_upwards [h1] with u hu
    rw [show c u = c v from hu]
  refine ⟨⟨⟨f, f, hff, hff⟩, hcont, hcont⟩, fun v => rfl, hff, fun v hv => ?_⟩
  have h1 : instruction h (c v) v = v := congrArg Subtype.val hv
  have h2 := hc.dom v
  generalize c v = s at h1 h2
  obtain ⟨i, _ | _⟩ := s
  · refine hne i _ ((h i).map_target h2) ?_
    rw [(h i).right_inv h2]
    exact h1.symm
  · exact hne i _ h2 h1

end Choices

/-! ### A walk that returns only at the limit (Section 1.3) -/

section Example

/-- The space `{0} ∪ {1/n : n ≥ 1}`, a subspace of the real line. -/
def Reciprocals : Set ℝ := {x | x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n}

/-- The point `1/n`, and the point `0` for `n = 0`. -/
noncomputable def recip (n : ℕ) : Reciprocals := ⟨1 / n, by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl (by simp)
  · exact Or.inr ⟨n, hn, rfl⟩⟩

theorem exists_recip (x : Reciprocals) : ∃ n, x = recip n := by
  obtain ⟨x, rfl | ⟨n, _, rfl⟩⟩ := x
  · exact ⟨0, Subtype.ext (by simp [recip])⟩
  · exact ⟨n, rfl⟩

theorem recip_injective : Function.Injective recip := fun n m h => by
  have h1 : (1 : ℝ) / n = 1 / m := congrArg Subtype.val h
  rw [one_div, one_div, inv_inj] at h1
  exact_mod_cast h1

/-- The number that is exchanged with `n`: 1 with 2, 3 with 4, and so on. -/
def pairNumber (n : ℕ) : ℕ := if n % 2 = 1 then n + 1 else n - 1

theorem pairNumber_pairNumber (n : ℕ) : pairNumber (pairNumber n) = n := by
  unfold pairNumber
  split_ifs <;> omega

theorem pairNumber_eq_self_iff {n : ℕ} : pairNumber n = n ↔ n = 0 := by
  unfold pairNumber
  split_ifs <;> omega

/-- The map that fixes `0` and exchanges `1/(2n-1)` and `1/(2n)`. -/
noncomputable def exchange (x : Reciprocals) : Reciprocals :=
  recip (pairNumber (exists_recip x).choose)

theorem exchange_recip (n : ℕ) : exchange (recip n) = recip (pairNumber n) := by
  unfold exchange
  rw [← recip_injective (exists_recip (recip n)).choose_spec]

theorem exchange_exchange (x : Reciprocals) : exchange (exchange x) = x := by
  obtain ⟨n, rfl⟩ := exists_recip x
  rw [exchange_recip, exchange_recip, pairNumber_pairNumber]

/-- The points `1/n` are isolated: no other point is closer than `1/(n(n+1))`. -/
theorem isOpen_singleton_recip {n : ℕ} (hn : 1 ≤ n) : IsOpen ({recip n} : Set Reciprocals) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine Metric.isOpen_singleton_iff.2 ⟨1 / (n * (n + 1)), by positivity, fun y hy => ?_⟩
  obtain ⟨m, rfl⟩ := exists_recip y
  by_contra hne
  have hnm : m ≠ n := fun e => hne (by rw [e])
  rw [Subtype.dist_eq, Real.dist_eq] at hy
  change |1 / (m : ℝ) - 1 / (n : ℝ)| < _ at hy
  refine absurd hy (not_lt.2 ?_)
  have h1 : 1 / (n * (n + 1) : ℝ) = 1 / n - 1 / (n + 1) := by
    field_simp
    ring
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rw [Nat.cast_zero, div_zero, zero_sub, abs_neg, abs_of_pos (by positivity), h1]
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases Nat.lt_or_gt_of_ne hnm with h | h
  · have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have h3 : 1 / (n * (n + 1) : ℝ) ≤ 1 / (m * (m + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h4 : 1 / (m * (m + 1) : ℝ) = 1 / m - 1 / (m + 1) := by
      field_simp
      ring
    have h5 : 1 / (n : ℝ) ≤ 1 / (m + 1) := one_div_le_one_div_of_le (by positivity) h2
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have h5 : 1 / (m : ℝ) ≤ 1 / (n + 1) := one_div_le_one_div_of_le (by positivity) h2
    have h6 := neg_abs_le (1 / (m : ℝ) - 1 / (n : ℝ))
    linarith

/-- **The exchange is continuous** (Section 1.3). The points `1/n` are isolated. It is continuous at 0, because the
two entries of each pair tend to 0 together: the partner of `1/n` is at most `2/n`. -/
theorem continuous_exchange : Continuous exchange := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨n, rfl⟩ := exists_recip x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ((recip 0 : Reciprocals) : ℝ) = 0 := by simp [recip]
    have h1 : ∀ y, dist (exchange y) (exchange (recip 0)) ≤ 2 * dist y (recip 0) := by
      intro y
      obtain ⟨k, rfl⟩ := exists_recip y
      rw [exchange_recip, exchange_recip, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        show pairNumber 0 = 0 from rfl, h0, sub_zero, sub_zero]
      change |1 / (pairNumber k : ℝ)| ≤ 2 * |1 / (k : ℝ)|
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [show pairNumber 0 = 0 from rfl]
      · have h2 : 1 ≤ pairNumber k ∧ k ≤ 2 * pairNumber k := by
          unfold pairNumber
          split_ifs <;> omega
        have h3 : (0 : ℝ) < pairNumber k := by exact_mod_cast h2.1
        have h4 : (k : ℝ) ≤ 2 * pairNumber k := by exact_mod_cast h2.2
        have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity), mul_one_div, div_le_div_iff₀ h3 hk']
        linarith
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h1 ?_)
    have h2 : Filter.Tendsto (fun y : Reciprocals => dist y (recip 0)) (𝓝 (recip 0)) (𝓝 0) := by
      have h3 : Continuous fun y : Reciprocals => dist y (recip 0) := continuous_id.dist continuous_const
      simpa using h3.tendsto (recip 0)
    simpa using h2.const_mul 2
  · have h1 : 𝓝 (recip n) = pure (recip n) := (isOpen_singleton_iff_nhds_eq_pure _).1 (isOpen_singleton_recip hn)
    rw [ContinuousAt, h1]
    exact Filter.tendsto_pure_left.2 fun s hs => mem_of_mem_nhds hs

/-- The exchange is a homeomorphism. -/
noncomputable def exchangeHomeo : Reciprocals ≃ₜ Reciprocals where
  toFun := exchange
  invFun := exchange
  left_inv := exchange_exchange
  right_inv := exchange_exchange
  continuous_toFun := continuous_exchange
  continuous_invFun := continuous_exchange

/-- The label from the source copy `X × {false}` onto the target copy `X × {true}` given by a
homeomorphism of `X`. -/
def copyLabel {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) :
    PartialHomeomorph (X × Bool) (X × Bool) where
  toFun p := (φ p.1, true)
  invFun p := (φ.symm p.1, false)
  source := {p | p.2 = false}
  target := {p | p.2 = true}
  map_source' _ _ := rfl
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨x, b⟩ hb
    exact Prod.ext (φ.symm_apply_apply x) (Eq.symm hb)
  right_inv' := by
    rintro ⟨x, b⟩ hb
    exact Prod.ext (φ.apply_symm_apply x) (Eq.symm hb)
  continuousOn_toFun := ((φ.continuous.comp continuous_fst).prodMk continuous_const).continuousOn
  continuousOn_invFun :=
    ((φ.symm.continuous.comp continuous_fst).prodMk continuous_const).continuousOn

theorem LS_copyLabel {X ι : Type*} [TopologicalSpace X] [Finite ι] (φ : ι → X ≃ₜ X) :
    LS fun i => copyLabel (φ i) := by
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  have h1 : ∀ᶠ u in 𝓝 v, u.2 = v.2 :=
    (continuous_snd.continuousAt (x := v)) ((isOpen_discrete {v.2}).mem_nhds rfl)
  filter_upwards [h1] with u hu
  ext ⟨i, _ | _⟩
  · change u.2 = true ↔ v.2 = true
    rw [hu]
  · change u.2 = false ↔ v.2 = false
    rw [hu]

/-- **A walk that returns only at the limit** (Section 1.3). The vertices are a source copy
`X × {false}` and a target copy `X × {true}` of `X = {0} ∪ {1/n : n ≥ 1}`. The first label (`false`)
preserves the coordinate. The second one (`true`) fixes the coordinate 0 and exchanges `1/(2n-1)` and
`1/(2n)`. The labels satisfy (LS). Go to the target by the first label and come back by the inverse of the
second. From 0 this walk returns to 0, and from every other point it ends at a different point. Every
neighborhood of 0 contains other points, so it contains both behaviors. -/
theorem walk_example : ∃ h : Bool → PartialHomeomorph (Reciprocals × Bool) (Reciprocals × Bool),
    LS h ∧ (∀ i, (h i).source = {p | p.2 = false} ∧ (h i).target = {p | p.2 = true}) ∧
    (∀ x, h false (x, false) = (x, true)) ∧ h true (recip 0, false) = (recip 0, true) ∧
    (∀ n, 1 ≤ n → h true (recip (2 * n - 1), false) = (recip (2 * n), true) ∧
      h true (recip (2 * n), false) = (recip (2 * n - 1), true)) ∧
    (∀ x, (x, false) ∈ (wordMap h [(false, true), (true, false)]).source ∧
      (wordMap h [(false, true), (true, false)] (x, false) = (x, false) ↔ x = recip 0)) ∧
    ∀ U ∈ 𝓝 (recip 0), ∃ x ∈ U, x ≠ recip 0 := by
  let φ : Bool → Reciprocals ≃ₜ Reciprocals := fun i => cond i exchangeHomeo (Homeomorph.refl _)
  refine ⟨fun i => copyLabel (φ i), LS_copyLabel φ, fun i => ⟨rfl, rfl⟩, fun x => rfl, ?_, ?_, ?_, ?_⟩
  · change (exchange (recip 0), true) = _
    rw [exchange_recip]
    rfl
  · intro n hn
    have h1 : pairNumber (2 * n - 1) = 2 * n := by
      unfold pairNumber
      split_ifs <;> omega
    have h2 : pairNumber (2 * n) = 2 * n - 1 := by
      unfold pairNumber
      split_ifs <;> omega
    constructor
    · change (exchange (recip (2 * n - 1)), true) = _
      rw [exchange_recip, h1]
    · change (exchange (recip (2 * n)), true) = _
      rw [exchange_recip, h2]
  · intro x
    refine ⟨⟨rfl, rfl, Set.mem_univ _⟩, ?_⟩
    change (exchange x, false) = (x, false) ↔ x = recip 0
    obtain ⟨n, rfl⟩ := exists_recip x
    rw [exchange_recip, Prod.mk.injEq, recip_injective.eq_iff, recip_injective.eq_iff,
      pairNumber_eq_self_iff]
    exact and_iff_left rfl
  · intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨recip (n + 1), hεU ?_, fun h => absurd (recip_injective h) (Nat.succ_ne_zero n)⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |1 / ((n + 1 : ℕ) : ℝ) - 1 / ((0 : ℕ) : ℝ)| < ε
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [Nat.cast_zero, div_zero, sub_zero, Nat.cast_add, Nat.cast_one, abs_of_pos h1]
    exact hn

end Example

end Paper1
