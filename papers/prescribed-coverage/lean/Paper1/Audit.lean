import Paper1.FirstProof
import Paper1.TestPolynomial
import Paper1.TheoremCd
import Paper1.Corollary21
import Paper1.BaireParadox
import Paper1.Means
import Paper1.Equidecomposition
import Paper1.NoSides
import Paper1.Examples9
import Paper1.Examples91
import Paper1.Examples92
import Paper1.Examples94
import Paper1.OneSpace
import Paper1.FixedDistance
import Paper1.DirectProof
import Paper1.PaperDistances
import Paper1.Lemma33
import Paper1.Section1
import Paper1.Lemma41
import Paper1.Statements
import Paper1.Printed
import Paper1.WorkedExamples
import Paper1.Coverage
import Paper1.ForestExample
import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Audit: do the Lean definitions say what the paper says?

1. `IsOddComp` agrees with Mathlib's connected components of the induced graph.
2. The margin used in the proofs agrees with `T(e,1)` of Definition 1.1, which asks for the
   proportional bound only on connected tests. This is the splitting argument of Section 1.1. The margin
   on a set `W` agrees with the margin of the induced graph `G ↾ W` (`T_induce_iff`).
3. The balls used in the proofs agree with Mathlib's graph distance.
4. Theorem O with the margin exactly as in Definition 1.1, and Lemma 5.1 with graph distance.
5. Theorem B with Mathlib's perfect matchings, and with meager sets as defined in the paper. Corollary 2.1 and
   Lemmas 3.1, 3.2 and 3.3 are in `Paper1/Statements.lean` with the hypotheses of the text and Mathlib's perfect
   matchings.
6. The hypotheses can be satisfied. Theorem O applies to one infinite binary tree over each rational
   number. Theorem C(c) applies to one infinite binary tree over each point of the Cantor space,
   which is not countable, and gives a clopen matching everywhere. Theorem B applies to the same
   graph as a Borel graph. Theorem C(b) applies to one infinite binary tree over each point of the
   Baire space, with a Cantor set to be covered and the ideal of meager sets. Both cases of
   Theorem C(d) apply to the same space, with closed sets that are not compact. Theorem C(a) applies
   to the two points of Figure 2. The test in Figure 1 is evaluated in `Paper1/Section1.lean`, and the
   polynomial of Figure 2 in `Paper1/TestPolynomial.lean`. Corollary 2.1 and the one-sided Borel
   matching apply to graphs in which the targets do not expand. The Baire paradoxical decompositions
   apply to an action of the free group on two letters on an uncountable space.
7. For Section 8: the free group on two letters is not amenable, and the integers are amenable.
   Corollary 8.2 gives clopen decompositions of a countable space without isolated points. By
   Corollary 8.3 there is no invariant mean on this space, and there is one on the integers.
   Corollary 8.4 applies to this space and the complement of one fiber. Corollary 8.5 applies to the
   two free generators and their inverses, on the space of the example at the end of Section 8.5.
8. For Theorem 9.5: the one-point compactification of the free group has an extension with a clopen
   decomposition into two copies. More examples are in `Paper1/Examples9.lean`.
9. For Theorem 9.1: its conclusion fails for the translations of the 3-adic integers, which form a
   minimal action. For a generic minimal action of the integers some clopen set contains every other
   point of each orbit. These examples are in `Paper1/Examples91.lean`, where the theorem is also
   written out for the system in the text of Section 9.1.
10. For Corollary 9.2: the graph of a generic minimal action of the integers has a clopen perfect
   matching, although it has no positive margin. For Corollary 9.3: for a generic action of the free
   group on two letters exactly four clopen pieces make two copies. See `Paper1/Examples92.lean`.
11. For Proposition 9.4: two translations between two copies of the 3-adic integers give a forest of
   infinite lines with two labels at every vertex (Examples94). The four labels in ForestExample
   give a forest with no invariant probability. This makes the second subspace nonempty too.
   Applying the proposition gives a tuple in it for which clopen matchings suffice.
12. Sections 6.5 and 6.6 are themselves an example for Theorem C(c), on a Polish space that countably many
   Borel partial transversals do not cover. See `Paper1/Example66.lean`. By `Paper1/FixedDistance.lean`
   the distances in Theorem C(c) cannot be replaced by a fixed one.
13. The margins in Lemma 4.1 and the first distances in Theorem C(d) are evaluated for `e = 1/2`. Theorem C(d)
   with the distances from the recursion of Section 6.2 applies to the same space as in item 6.
-/

namespace Paper1

section Components

variable {V : Type*} {G : SimpleGraph V}

/-- `IsOddComp G univ S c` says that `c` is the vertex set of a connected component of `G - S`, and
that its size is odd. -/
theorem isOddComp_iff {S c : Finset V} : IsOddComp G Set.univ S c ↔
    Odd c.card ∧ ∃ K : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
      Subtype.val '' K.supp = (c : Set V) := by
  constructor
  · intro h
    refine ⟨h.odd, ?_⟩
    obtain ⟨a, ha⟩ := h.nonempty
    have haS : a ∈ ((S : Set V)ᶜ) := fun h' => h.disj a ha (Finset.mem_coe.1 h')
    refine ⟨(G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨a, haS⟩, ?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hreach := SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hx)
      obtain ⟨w⟩ := hreach.symm
      have key : ∀ (u v : ((S : Set V)ᶜ : Set V)), (G.induce ((S : Set V)ᶜ)).Walk u v →
          (u : V) ∈ c → (v : V) ∈ c := by
        intro u v w
        induction w with
        | nil => exact id
        | @cons u v _ hadj _ ih =>
          exact fun hu => ih ((h.closed u hu v (Set.mem_univ _) hadj).resolve_right
            fun h' => v.2 (Finset.mem_coe.2 h'))
      exact Finset.mem_coe.2 (key _ _ w ha)
    · intro x hx
      have h1 := h.induct (p := fun x => ∃ hxS : x ∈ ((S : Set V)ᶜ),
          (⟨x, hxS⟩ : ((S : Set V)ᶜ : Set V)) ∈
            ((G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨a, haS⟩).supp) ha
        ⟨haS, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩ (by
          rintro y _ z hz hyz ⟨hyS, hy⟩
          have hzS : z ∈ ((S : Set V)ᶜ) := fun h' => h.disj z hz (Finset.mem_coe.1 h')
          refine ⟨hzS, ?_⟩
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
          rw [← hy]
          have hadj : (G.induce ((S : Set V)ᶜ)).Adj ⟨y, hyS⟩ ⟨z, hzS⟩ := hyz
          exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm)
        x (Finset.mem_coe.1 hx)
      obtain ⟨hxS, h2⟩ := h1
      exact ⟨⟨x, hxS⟩, h2, rfl⟩
  · rintro ⟨hodd, K, hK⟩
    have hmem : ∀ x, x ∈ c ↔ ∃ y ∈ K.supp, (y : V) = x := fun x => by
      rw [← Finset.mem_coe, ← hK]
      exact Iff.rfl
    have hstep : ∀ (y : ((S : Set V)ᶜ : Set V)) (z : V), y ∈ K.supp → z ∉ S → G.Adj y z → z ∈ c := by
      intro y z hy hz hyz
      have hzS : z ∈ ((S : Set V)ᶜ) := fun h' => hz (Finset.mem_coe.1 h')
      refine (hmem z).2 ⟨⟨z, hzS⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
      rw [← hy]
      have hadj : (G.induce ((S : Set V)ᶜ)).Adj y ⟨z, hzS⟩ := hyz
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    refine ⟨hodd, fun _ _ => Set.mem_univ _, ?_, ?_, ?_⟩
    · intro x hx hxS
      obtain ⟨y, _, rfl⟩ := (hmem x).1 hx
      exact y.2 (Finset.mem_coe.2 hxS)
    · refine connected_of_spread (Finset.card_pos.1 hodd.pos) ?_
      rintro p ⟨a, ha, hpa⟩ hp x hx
      obtain ⟨s, hs, rfl⟩ := (hmem a).1 ha
      obtain ⟨t, ht, rfl⟩ := (hmem x).1 hx
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact
        (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hs).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 ht).symm)
      clear ha hx ht
      induction w with
      | nil => exact hpa
      | @cons s s' _ hadj _ ih =>
        have hs'S : (s' : V) ∉ S := fun h' => s'.2 (Finset.mem_coe.2 h')
        have hs'c := hstep s s' hs hs'S hadj
        have hs' : s' ∈ K.supp := by
          obtain ⟨y, hy, e⟩ := (hmem s').1 hs'c
          rwa [Subtype.ext e] at hy
        exact ih hs' (hp _ ((hmem _).2 ⟨s, hs, rfl⟩) _ hs'c hadj hpa)
    · intro x hx y _ hxy
      obtain ⟨s, hs, rfl⟩ := (hmem x).1 hx
      by_cases hyS : y ∈ S
      · exact Or.inr hyS
      · exact Or.inl (hstep s y hs hyS hxy)

end Components

section Definition11

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- `T(e,1)` is the same as the margin used in the proofs of Theorems O and A. This contains the
splitting argument of Section 1.1. -/
theorem T_one_iff {e : ℝ} (he : 0 ≤ e) : T G e 1 ↔ TutteMargin G Set.univ e :=
  T_iff.trans (cutoffMargin_one_iff he)

/-- The balls used in the proofs are the balls for the graph distance in `H = G ↾ W`. -/
theorem mem_ball_iff_edist {a : W} {r : ℕ} : ∀ {b : W},
    (b : V) ∈ ball G W {(a : V)} r ↔ (G.induce W).edist a b ≤ r := by
  intro b
  constructor
  · intro h
    induction r generalizing b with
    | zero =>
      have h : (b : V) = a := h
      rw [Subtype.ext h]
      simp
    | succ r ih =>
      rcases h with h | ⟨_, y, hy, hyb⟩
      · exact (ih h).trans (by exact_mod_cast Nat.le_succ r)
      · have hyW : y ∈ W := ball_subset (Set.singleton_subset_iff.2 a.2) r hy
        have hadj : (G.induce W).Adj ⟨y, hyW⟩ b := hyb
        calc (G.induce W).edist a b
            ≤ (G.induce W).edist a ⟨y, hyW⟩ + (G.induce W).edist ⟨y, hyW⟩ b :=
              SimpleGraph.edist_triangle
          _ ≤ r + 1 := add_le_add (ih (b := ⟨y, hyW⟩) hy)
              (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.2 hadj))
          _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · intro h
    have hne : (G.induce W).edist a b ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top r) h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ r := by
      rw [← hp] at h
      exact_mod_cast h
    have key : ∀ (u v : W) (q : (G.induce W).Walk u v),
        (v : V) ∈ ball G W {(u : V)} q.length := by
      intro u v q
      induction q with
      | nil => exact rfl
      | @cons u v w hadj q ih =>
        have hadj' : G.Adj (u : V) v := hadj
        have h2 := ball_add (mem_ball_one v.2 hadj') ih
        rwa [Nat.add_comm] at h2
    exact ball_mono hlen (key a b p)

/-- **Lemma 5.1**, with the margins of Definition 1.1 and the distance in `H = G ↾ W` as in the paper. -/
theorem lemma51 {ι : Type*} {Z : ι → Set V} (hZW : ∀ i, Z i ⊆ W) {δ : ℝ} (hδ : 0 < δ)
    (hT : T (G.induce W) δ 1) (hTi : ∀ i, T (G.induce (W \ Z i)) δ 1) {R : ℕ} (hR : 6 / δ ≤ R)
    (hsep : ∀ i j, i ≠ j → ∀ a b : W, (a : V) ∈ Z i → (b : V) ∈ Z j →
      ((2 * R + 2 : ℕ) : ℕ∞) < (G.induce W).edist a b) :
    T (G.induce (W \ ⋃ i, Z i)) (δ / 2) 1 :=
  (T_induce_iff (half_pos hδ).le).2 <|
    separated_removals hZW hδ ((T_induce_iff hδ.le).1 hT) (fun i => (T_induce_iff hδ.le).1 (hTi i)) hR
      fun i j hij a ha b hb h =>
        absurd (mem_ball_iff_edist (a := ⟨a, hZW i ha⟩) (b := ⟨b, hZW j hb⟩).1 h)
          (not_le.2 (hsep i j hij ⟨a, hZW i ha⟩ ⟨b, hZW j hb⟩ ha hb))

end Definition11

/-- **Theorem O with the margin exactly as in Definition 1.1.** -/
theorem theoremO_definition11 {V ι : Type*} [TopologicalSpace V] [T2Space V]
    [RegularSpace V] [Countable V] (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {e : ℝ} (he : 0 < e)
    (hT : T (labelGraph h) e 1) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s :=
  theoremO h hne hLS he ((T_one_iff he.le).1 hT)

section TheoremB

variable {V : Type*}

/-- "Comeager" in Theorem B has the paper's meaning: countably many nowhere dense sets cover the
complement. -/
theorem comeager_iff [TopologicalSpace V] {Y : Set V} : IsMeagre Yᶜ ↔
    ∃ S : Set (Set V), (∀ s ∈ S, IsNowhereDense s) ∧ S.Countable ∧ Yᶜ ⊆ ⋃₀ S :=
  isMeagre_iff_countable_union_isNowhereDense

/-- The matching in Theorem B is a perfect matching of `G ↾ Y` in Mathlib's sense. -/
theorem IsBorelPerfectMatching.exists_subgraph [MeasurableSpace V] {G : SimpleGraph V} {Y : Set V}
    {M : Set (V × V)} (h : IsBorelPerfectMatching G Y M) :
    ∃ H : (G.induce Y).Subgraph, H.IsPerfectMatching ∧
      ∀ v w : Y, H.Adj v w ↔ ((v : V), (w : V)) ∈ M := by
  let H : (G.induce Y).Subgraph :=
    { verts := Set.univ
      Adj := fun v w => ((v : V), (w : V)) ∈ M
      adj_sub := fun {v w} hvw => (h.edge _ _ hvw).2.2
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun v w hvw => h.symm _ _ hvw⟩ }
  refine ⟨H, SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun v => ?_, fun _ _ => Iff.rfl⟩
  obtain ⟨w, hw, huniq⟩ := h.partner v v.2
  exact ⟨⟨w, (h.edge _ _ hw).2.1⟩, hw, fun w' hw' => Subtype.ext (huniq _ hw')⟩

/-- **Theorem B in Mathlib's terms.** Apart from the margin `T` of Definition 1.1, every notion in
this statement is Mathlib's own. -/
theorem theoremB_mathlib [MeasurableSpace V] [StandardBorelSpace V] (G : SimpleGraph V)
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, (G.neighborSet v).Finite)
    {e : ℝ} (he : 0 < e) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hT : T G e t₀)
    {𝒯 : Set (TopologicalSpace V)} (h𝒯 : 𝒯.Countable) (hP : ∀ t ∈ 𝒯, @PolishSpace V t)
    (hB : ∀ t ∈ 𝒯, @BorelSpace V t _) {𝒞 : Set G.ConnectedComponent} (h𝒞 : 𝒞.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ (∃ 𝒟 : Set G.ConnectedComponent, Y = ⋃ c ∈ 𝒟, c.supp) ∧
      (∀ c ∈ 𝒞, c.supp ⊆ Y) ∧ (∀ t ∈ 𝒯, @IsMeagre V t Yᶜ) ∧
      ∃ H : (G.induce Y).Subgraph, H.IsPerfectMatching ∧
        MeasurableSet {p : V × V | ∃ v w : Y, H.Adj v w ∧ ((v : V), (w : V)) = p} := by
  obtain ⟨Y, hYm, hYi, hYC, hYt, M, hM⟩ := theoremB G hG hlf he ht₀ hT h𝒯 hP hB h𝒞
  obtain ⟨H, hH, hHM⟩ := hM.exists_subgraph
  refine ⟨Y, hYm, hYi, hYC, hYt, H, hH, ?_⟩
  have e : {p : V × V | ∃ v w : Y, H.Adj v w ∧ ((v : V), (w : V)) = p} = M := by
    ext ⟨v, w⟩
    constructor
    · rintro ⟨v', w', h1, h2⟩
      rw [← h2]
      exact (hHM _ _).1 h1
    · intro h1
      obtain ⟨hv, hw, _⟩ := hM.edge _ _ h1
      exact ⟨⟨v, hv⟩, ⟨w, hw⟩, (hHM _ _).2 h1, rfl⟩
  rw [e]
  exact hM.measurable

end TheoremB

section Example

open Topology

variable (X : Type*) [TopologicalSpace X]

/-- The label that adds the letter `b` in front of the word and keeps the point of `X`. -/
def child (b : Bool) : PartialHomeomorph (Word × X) (Word × X) where
  toFun p := (Word.cons b p.1, p.2)
  invFun p := (Word.tail p.1, p.2)
  source := Set.univ
  target := {p | ∃ w, p.1 = Word.cons b w}
  map_source' p _ := ⟨p.1, rfl⟩
  map_target' _ _ := Set.mem_univ _
  left_inv' _ _ := rfl
  right_inv' := by
    rintro ⟨_, x⟩ ⟨w, rfl⟩
    rfl
  continuousOn_toFun := (((continuous_of_discreteTopology (f := Word.cons b)).comp
    continuous_fst).prodMk continuous_snd).continuousOn
  continuousOn_invFun := (((continuous_of_discreteTopology (f := Word.tail)).comp
    continuous_fst).prodMk continuous_snd).continuousOn

theorem child_ne (b : Bool) (p : Word × X) : child X b p ≠ p := fun h =>
  Nat.succ_ne_self (Word.len p.1) (congrArg (fun q : Word × X => Word.len q.1) h)

theorem child_LS : LS (child X) := by
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  have h : ∀ᶠ u : Word × X in 𝓝 v, u.1 = v.1 :=
    continuous_fst.continuousAt.eventually ((isOpen_discrete {v.1}).mem_nhds rfl)
  filter_upwards [h] with u hu
  ext ⟨i, _ | _⟩
  · change (∃ w, u.1 = Word.cons i w) ↔ ∃ w, v.1 = Word.cons i w
    rw [hu]
  · exact Iff.rfl

theorem child_adj {p q : Word × X} (h : (labelGraph (child X)).Adj p q) :
    (∃ b, q = (Word.cons b p.1, p.2)) ∨ ∃ b, p = (Word.cons b q.1, q.2) := by
  obtain ⟨_, ⟨b, _, h⟩ | ⟨b, _, h⟩⟩ := h
  · exact Or.inl ⟨b, h.symm⟩
  · exact Or.inr ⟨b, h.symm⟩

theorem adj_child (p : Word × X) (b : Bool) :
    (labelGraph (child X)).Adj p (Word.cons b p.1, p.2) :=
  ⟨fun h => child_ne X b p h.symm, Or.inl ⟨b, Set.mem_univ _, rfl⟩⟩

/-- One binary tree over each point of `X`. This graph has Tutte margin `1/3`. -/
theorem tree_margin : TutteMargin (labelGraph (child X)) Set.univ (1 / (2 + 1)) := by
  classical
  refine tutteMargin_of_hallMargin (A := {p | Even (Word.len p.1)}) ?_ zero_le_one ?_
  · intro p q h
    rcases child_adj X h with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ((Nat.even_add_one (n := Word.len p.1)).not.trans not_not).symm
    · exact Nat.even_add_one (n := Word.len q.1)
  · intro E _
    let f : Word × X → Word × X := fun p => (Word.cons true p.1, p.2)
    let g : Word × X → Word × X := fun p => (Word.cons false p.1, p.2)
    have hf : Function.Injective f := fun a b h =>
      Prod.ext (Word.cons_inj (congrArg Prod.fst h)).2
        (show (f a).2 = (f b).2 from congrArg Prod.snd h)
    have hg : Function.Injective g := fun a b h =>
      Prod.ext (Word.cons_inj (congrArg Prod.fst h)).2
        (show (g a).2 = (g b).2 from congrArg Prod.snd h)
    have hd : Disjoint (E.image f) (E.image g) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, _, h⟩ := Finset.mem_image.1 hx'
      exact Bool.noConfusion (Word.cons_inj (congrArg Prod.fst h)).1
    have hfin : {y | ∃ x ∈ E, (labelGraph (child X)).Adj x y}.Finite := by
      refine ((E.image f ∪ E.image g) ∪
        E.image (fun p => (Word.tail p.1, p.2))).finite_toSet.subset ?_
      rintro y ⟨x, hx, h⟩
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
      rcases child_adj X h with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · cases b
        · exact Or.inl (Or.inr (Finset.mem_image_of_mem g hx))
        · exact Or.inl (Or.inl (Finset.mem_image_of_mem f hx))
      · exact Or.inr (Finset.mem_image.2 ⟨_, hx, rfl⟩)
    have hsub : ((E.image f ∪ E.image g : Finset (Word × X)) : Set (Word × X)) ⊆
        {y | ∃ x ∈ E, (labelGraph (child X)).Adj x y} := by
      intro y hy
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        exact ⟨x, hx, adj_child X x true⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        exact ⟨x, hx, adj_child X x false⟩
    have h1 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg] at h1
    have h2 : (E.card : ℝ) + E.card ≤ {y | ∃ x ∈ E, (labelGraph (child X)).Adj x y}.ncard := by
      exact_mod_cast h1
    linarith

/-- All hypotheses of Theorem O hold on `Word × ℚ`, a space without isolated points. -/
theorem example_rat : ∃ P : Bool → Set (Word × ℚ),
    (∀ i, P i ⊆ (child ℚ i).source ∧ IsClopen (P i) ∧ IsClopen (child ℚ i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (child ℚ) P s :=
  theoremO (child ℚ) (fun b p _ => child_ne ℚ b p) (child_LS ℚ) (by norm_num) (tree_margin ℚ)

/-- Points in one component of the graph lie over the same point of `X`. -/
theorem snd_eq_of_reachable {p q : Word × X} (h : (labelGraph (child X)).Reachable p q) :
    p.2 = q.2 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    rcases child_adj X hadj with ⟨b, h⟩ | ⟨b, h⟩
    · rw [h] at ih
      exact ih
    · rw [h]
      exact ih

/-- All hypotheses of Theorem C(c) hold on `Word × (ℕ → Bool)`, which is uncountable. The closed set
`K (j + 1)` consists of all points with the word number `j`, and `t j = 8 * 2 ^ j`. -/
theorem example_cantor : ∃ P : Bool → Set (Word × (ℕ → Bool)),
    (∀ i, P i ⊆ (child (ℕ → Bool) i).source ∧ IsClopen (P i) ∧
      IsClopen (child (ℕ → Bool) i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (child (ℕ → Bool)) P s := by
  haveI : Nonempty Word := ⟨([] : List Bool)⟩
  obtain ⟨w, hw⟩ := exists_surjective_nat Word
  have hsum : HasSum (fun j : ℕ => 2 * ((1 : ℕ) : ℝ) / ((8 * 2 ^ (j + 1) : ℕ) : ℝ)) (1 / 4) := by
    have h := hasSum_geometric_two.mul_left (1 / 8 : ℝ)
    have e1 : (fun j : ℕ => 2 * ((1 : ℕ) : ℝ) / ((8 * 2 ^ (j + 1) : ℕ) : ℝ)) =
        fun j => (1 / 8 : ℝ) * (1 / 2) ^ j := by
      funext j
      have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
      push_cast
      rw [one_div_pow, pow_succ]
      field_simp
    rw [e1]
    convert h using 1
    norm_num
  have hK : ∀ j, IsClopen {v : Word × (ℕ → Bool) | v.1 = w j} := fun j =>
    (isClopen_discrete {w j}).preimage continuous_fst
  have hsep : ∀ j, ∀ x ∈ {v : Word × (ℕ → Bool) | v.1 = w j},
      ∀ y ∈ {v : Word × (ℕ → Bool) | v.1 = w j}, x ≠ y →
      ((2 * (8 * 2 ^ (j + 1)) : ℕ) : ℕ∞) < (labelGraph (child (ℕ → Bool))).edist x y := by
    intro j x hx y hy hxy
    rw [SimpleGraph.edist_eq_top_of_not_reachable fun h =>
      hxy (Prod.ext (hx.trans hy.symm) (snd_eq_of_reachable _ h))]
    exact ENat.coe_lt_top _
  refine theoremC_c_everywhere isTopologicalBasis_isClopen (child (ℕ → Bool))
    (fun b p _ => child_ne _ b p) (child_LS _) (e := 1 / (2 + 1)) (fun j => 8 * 2 ^ j) (fun _ => 1)
    (by norm_num) ?_ (fun j => ?_) (fun _ => le_rfl) hsum.summable ?_ (fun j => {v | v.1 = w (j - 1)})
    (fun j => (hK j).1) hsep (fun j => return_bound_of_clopen (hK j) (hsep j)) ?_
  · exact T_iff.2 (((cutoffMargin_one_iff (by norm_num)).2 (tree_margin _)).mono le_rfl
      (by norm_num))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
  · rw [hsum.tsum_eq]
    norm_num
  · refine Set.eq_univ_of_forall fun v => ?_
    obtain ⟨j, hj⟩ := hw v.1
    exact Set.mem_iUnion.2 ⟨j, hj.symm⟩

/-- All hypotheses of Theorem B hold for the same graph on `Word × (ℕ → Bool)`. Here the list of
topologies consists of the usual topology, and one component is prescribed. -/
theorem example_borel : ∃ Y : Set (Word × (ℕ → Bool)), MeasurableSet Y ∧
    IsInvariant (labelGraph (child (ℕ → Bool))) Y ∧ (([] : List Bool), fun _ => false) ∈ Y ∧
    IsMeagre Yᶜ ∧ ∃ M, IsBorelPerfectMatching (labelGraph (child (ℕ → Bool))) Y M := by
  have hadj : ∀ p q : Word × (ℕ → Bool), (labelGraph (child (ℕ → Bool))).Adj p q ↔
      ∃ b, q = (Word.cons b p.1, p.2) ∨ p = (Word.cons b q.1, q.2) := by
    intro p q
    constructor
    · intro h
      rcases child_adj _ h with ⟨b, h⟩ | ⟨b, h⟩
      exacts [⟨b, Or.inl h⟩, ⟨b, Or.inr h⟩]
    · rintro ⟨b, h | h⟩
      · rw [h]
        exact adj_child _ p b
      · rw [h]
        exact (adj_child _ q b).symm
  have hcons : ∀ b, Measurable fun p : Word × (ℕ → Bool) => (Word.cons b p.1, p.2) := fun b =>
    ((measurable_of_countable (Word.cons b)).comp measurable_fst).prodMk measurable_snd
  have hG : MeasurableSet {p : (Word × (ℕ → Bool)) × (Word × (ℕ → Bool)) |
      (labelGraph (child (ℕ → Bool))).Adj p.1 p.2} := by
    have e : {p : (Word × (ℕ → Bool)) × (Word × (ℕ → Bool)) |
        (labelGraph (child (ℕ → Bool))).Adj p.1 p.2} =
        ⋃ b, ({p | p.2 = (Word.cons b p.1.1, p.1.2)} ∪ {p | p.1 = (Word.cons b p.2.1, p.2.2)}) := by
      ext p
      simp only [Set.mem_setOf_eq, hadj, Set.mem_iUnion, Set.mem_union]
    rw [e]
    exact MeasurableSet.iUnion fun b =>
      (measurableSet_eq_fun measurable_snd ((hcons b).comp measurable_fst)).union
        (measurableSet_eq_fun measurable_fst ((hcons b).comp measurable_snd))
  have hlf : ∀ v, {w | (labelGraph (child (ℕ → Bool))).Adj v w}.Finite := by
    intro v
    refine (Set.toFinite {(Word.cons true v.1, v.2), (Word.cons false v.1, v.2),
      (Word.tail v.1, v.2)}).subset fun w hw => ?_
    rcases child_adj _ hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  let t : TopologicalSpace (Word × (ℕ → Bool)) := inferInstance
  let c := (labelGraph (child (ℕ → Bool))).connectedComponentMk (([] : List Bool), fun _ => false)
  have hP : ∀ t' ∈ ({t} : Set (TopologicalSpace (Word × (ℕ → Bool)))), @PolishSpace _ t' := by
    rintro _ rfl
    exact inferInstanceAs (PolishSpace (Word × (ℕ → Bool)))
  have hB : ∀ t' ∈ ({t} : Set (TopologicalSpace (Word × (ℕ → Bool)))), @BorelSpace _ t' _ := by
    rintro _ rfl
    exact inferInstanceAs (BorelSpace (Word × (ℕ → Bool)))
  obtain ⟨Y, hYm, hYi, hYC, hYt, hM⟩ := theoremB (labelGraph (child (ℕ → Bool))) hG hlf
    (e := 1 / (2 + 1)) (by norm_num) le_rfl ((T_one_iff (by norm_num)).2 (tree_margin _))
    (Set.countable_singleton t) hP hB (Set.countable_singleton c)
  exact ⟨Y, hYm, hYi, hYC c rfl SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
    hYt t rfl, hM⟩

/-- `Word × (ℕ → ℕ)` has a base of clopen sets. -/
theorem baire_clopen_base :
    TopologicalSpace.IsTopologicalBasis {C : Set (Word × (ℕ → ℕ)) | IsClopen C} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hC => hC.2) ?_
  rintro ⟨w, x⟩ U hx hU
  obtain ⟨A, B, hA, hB, hwA, hxB, hAB⟩ := isOpen_prod_iff.1 hU w x hx
  obtain ⟨_, ⟨z, n, rfl⟩, hxz, hzB⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ => ℕ).exists_subset_of_mem_open hxB hB
  have hz : IsClopen (PiNat.cylinder z n) := by
    have e : PiNat.cylinder z n = ⋂ i ∈ Set.Iio n, (fun y : ℕ → ℕ => y i) ⁻¹' {z i} := by
      ext y
      simp only [PiNat.mem_cylinder_iff, Set.mem_iInter, Set.mem_Iio, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [e]
    exact (Set.finite_Iio n).isClopen_biInter fun i _ =>
      (isClopen_discrete {z i}).preimage (continuous_apply i)
  exact ⟨{w} ×ˢ PiNat.cylinder z n, (isClopen_discrete {w}).prod hz, ⟨rfl, hxz⟩,
    fun p hp => hAB ⟨(Set.mem_singleton_iff.1 hp.1).symm ▸ hwA, hzB hp.2⟩⟩

/-- All hypotheses of Theorem C(b) hold on `Word × (ℕ → ℕ)`, which is neither countable nor compact.
The prescribed compact set consists of the empty word over all sequences of zeros and ones, and the
ideal consists of the meager sets. -/
theorem example_baire : ∃ U : Set (Word × (ℕ → ℕ)), IsOpen U ∧
    (∀ x : ℕ → ℕ, (∀ n, x n ≤ 1) → (Word.nil, x) ∈ U) ∧ ¬IsMeagre U ∧
    (∃ P, ClopenMatchingOn (child (ℕ → ℕ)) U P) ∧
    ∃ M : ((labelGraph (child (ℕ → ℕ))).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  let K : Set (Word × (ℕ → ℕ)) :=
    {Word.nil} ×ˢ Set.pi Set.univ fun _ : ℕ => Set.Iic 1
  have hK : IsCompact K :=
    isCompact_singleton.prod (isCompact_univ_pi fun _ => (Set.finite_Iic 1).isCompact)
  have hKt : IsPartialTransversal (labelGraph (child (ℕ → ℕ))) K := fun p hp q hq hpq =>
    Prod.ext ((Set.mem_singleton_iff.1 hp.1).trans (Set.mem_singleton_iff.1 hq.1).symm)
      (snd_eq_of_reachable _ hpq)
  have hI : IsSigmaIdeal {A : Set (Word × (ℕ → ℕ)) | IsMeagre A} :=
    ⟨IsMeagre.empty, fun hAB hB => IsMeagre.mono hAB hB, fun _ hA => isMeagre_iUnion hA⟩
  have hne : (Set.univ : Set (Word × (ℕ → ℕ))).Nonempty := ⟨(Word.nil, fun _ => 0), trivial⟩
  obtain ⟨U, hU, hKU, hUI, hP, hM⟩ := theoremC_b baire_clopen_base (child (ℕ → ℕ))
    (fun b p _ => child_ne _ b p) (child_LS _) (e := 1 / (2 + 1)) (by norm_num)
    ((T_one_iff (by norm_num)).2 (tree_margin _)) (fun _ : Unit => K) (fun _ => hK) (fun _ => hKt)
    (fun _ : Unit => {A | IsMeagre A}) (fun _ => hI) (fun _ => Set.univ) (fun _ => inferInstance)
    fun _ => not_isMeagre_of_isOpen isOpen_univ hne
  exact ⟨U, hU, fun x hx => hKU () ⟨rfl, fun n _ => hx n⟩, hUI (), hP, hM⟩

/-- The trees are bipartite, since a step changes the length of the word by one. -/
theorem tree_bipartite : (labelGraph (child X)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun p => if Even (Word.len p.1) then (0 : Fin 2) else 1) ?_⟩
  intro p q h
  have h1 : Even (Word.len p.1) ↔ ¬Even (Word.len q.1) := by
    rcases child_adj X h with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ((Nat.even_add_one (n := Word.len p.1)).not.trans not_not).symm
    · exact Nat.even_add_one (n := Word.len q.1)
  by_cases h2 : Even (Word.len q.1) <;> simp [h1, h2]

/-- Closed sets that cover `Word × (ℕ → ℕ)`. All points of `K (j + 1)` have the same word, so
distinct points of it lie in different components. These sets are not compact. -/
theorem exists_closed_cover : ∃ K : ℕ → Set (Word × (ℕ → ℕ)), (∀ j, IsClosed (K (j + 1))) ∧
    ⋃ j, K (j + 1) = Set.univ ∧ (∀ j, ¬IsCompact (K (j + 1))) ∧
    ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y → ∀ s : ℕ,
      (s : ℕ∞) < (labelGraph (child (ℕ → ℕ))).edist x y := by
  haveI : Nonempty Word := ⟨Word.nil⟩
  obtain ⟨w, hw⟩ := exists_surjective_nat Word
  refine ⟨fun j => {v | v.1 = w (j - 1)}, fun j =>
    (isClosed_discrete {w j}).preimage continuous_fst, ?_, fun j hc => ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun v => ?_
    obtain ⟨j, hj⟩ := hw v.1
    exact Set.mem_iUnion.2 ⟨j, hj.symm⟩
  · -- the first coordinate of the sequence would take only finitely many values
    have h1 : IsCompact ((fun v : Word × (ℕ → ℕ) => v.2 0) '' {v | v.1 = w (j + 1 - 1)}) :=
      hc.image ((continuous_apply 0).comp continuous_snd)
    have h2 : (fun v : Word × (ℕ → ℕ) => v.2 0) '' {v | v.1 = w (j + 1 - 1)} = Set.univ :=
      Set.eq_univ_of_forall fun n => ⟨(w (j + 1 - 1), fun _ => n), rfl, rfl⟩
    rw [h2] at h1
    exact Set.infinite_univ h1.finite_of_discrete
  · intro j x hx y hy hxy s
    rw [SimpleGraph.edist_eq_top_of_not_reachable fun h =>
      hxy (Prod.ext (hx.trans hy.symm) (snd_eq_of_reachable _ h))]
    exact ENat.coe_lt_top _

/-- All hypotheses of Theorem C(d) hold on `Word × (ℕ → ℕ)`, in the bipartite case. The closed sets
are not compact, so part (b) does not cover them. -/
theorem example_closed_bipartite : ∃ P : Bool → Set (Word × (ℕ → ℕ)),
    (∀ i, P i ⊆ (child (ℕ → ℕ) i).source ∧ IsClopen (P i) ∧
      IsClopen (child (ℕ → ℕ) i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (child (ℕ → ℕ)) P s := by
  obtain ⟨K, hK, hcov, _, hfar⟩ := exists_closed_cover
  exact everywhere_of_cover hcov (theoremC_d_bipartite baire_clopen_base (child (ℕ → ℕ))
    (fun b p _ => child_ne _ b p) (child_LS _) (tree_bipartite _) (e := 1 / (2 + 1))
    (by norm_num) ((T_one_iff (by norm_num)).2 (tree_margin _)) K hK
    fun j x hx y hy hxy => hfar j x hx y hy hxy _)

/-- The same example in the case of bounded lists. There are two labels, so a signed list has at most
four members. -/
theorem example_closed_bounded : ∃ P : Bool → Set (Word × (ℕ → ℕ)),
    (∀ i, P i ⊆ (child (ℕ → ℕ) i).source ∧ IsClopen (P i) ∧
      IsClopen (child (ℕ → ℕ) i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (child (ℕ → ℕ)) P s := by
  obtain ⟨K, hK, hcov, _, hfar⟩ := exists_closed_cover
  have h4 : ENat.card (Bool × Bool) = ((4 : ℕ) : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card]
    rfl
  exact everywhere_of_cover hcov (theoremC_d_bounded baire_clopen_base (child (ℕ → ℕ))
    (fun b p _ => child_ne _ b p) (child_LS _) (Δ := 4)
    (fun v => Set.encard_le_card.trans h4.le) (e := 1 / (2 + 1)) (by norm_num)
    ((T_one_iff (by norm_num)).2 (tree_margin _)) K hK
    fun j x hx y hy hxy => hfar j x hx y hy hxy _)

/-- The same space, with the distances from the recursion of Section 6.2, in the bipartite case. -/
theorem example_closed_bipartite_text : ∃ P : Bool → Set (Word × (ℕ → ℕ)),
    (∀ i, P i ⊆ (child (ℕ → ℕ) i).source ∧ IsClopen (P i) ∧
      IsClopen (child (ℕ → ℕ) i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (child (ℕ → ℕ)) P s := by
  obtain ⟨K, hK, hcov, _, hfar⟩ := exists_closed_cover
  exact everywhere_of_cover hcov (theoremC_d_bipartite_text baire_clopen_base (child (ℕ → ℕ))
    (fun b p _ => child_ne _ b p) (child_LS _) (tree_bipartite _) (e := 1 / (2 + 1))
    (by norm_num) ((T_one_iff (by norm_num)).2 (tree_margin _)) K hK
    fun j x hx y hy hxy => hfar j x hx y hy hxy _)

/-- The same space, with the distances from the recursion of Section 6.2, for bounded lists. -/
theorem example_closed_bounded_text : ∃ P : Bool → Set (Word × (ℕ → ℕ)),
    (∀ i, P i ⊆ (child (ℕ → ℕ) i).source ∧ IsClopen (P i) ∧
      IsClopen (child (ℕ → ℕ) i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (child (ℕ → ℕ)) P s := by
  obtain ⟨K, hK, hcov, _, hfar⟩ := exists_closed_cover
  have h4 : ENat.card (Bool × Bool) = ((4 : ℕ) : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card]
    rfl
  exact everywhere_of_cover hcov (theoremC_d_bounded_text baire_clopen_base (child (ℕ → ℕ))
    (fun b p _ => child_ne _ b p) (child_LS _) (Δ := 4)
    (fun v => Set.encard_le_card.trans h4.le) (e := 1 / (2 + 1)) (by norm_num)
    ((T_one_iff (by norm_num)).2 (tree_margin _)) K hK
    fun j x hx y hy hxy => hfar j x hx y hy hxy _)

/-- For `e = 1/2` the margin of Lemma 4.1 for bipartite graphs is `1/101`. -/
theorem bipartiteMargin_half : bipartiteMargin (1 / 2) = 1 / 101 := by
  unfold bipartiteMargin
  norm_num

/-- For `e = 1/2` and signed lists with at most 3 members the margin of Lemma 4.1 is `1/331776`. -/
theorem boundedMargin_half_three : boundedMargin 3 (1 / 2) = 1 / 331776 := by
  unfold boundedMargin
  norm_num

/-- For the same `e`, with `D = 3` and `|B₁| = 16`, the numbers of Section 4.4 are `c = 12` and `λ = 384`, and the
margin at the end of Section 4.5 is `1/295680`. -/
theorem textMargin_half_three : textMargin (1 / 2) 3 16 = 1 / 295680 := by
  have h2 : ⌈2 * (2 * ((3 : ℕ) : ℝ) / (1 / 2)) * (16 : ℝ)⌉₊ = 384 := by
    rw [show 2 * (2 * ((3 : ℕ) : ℝ) / (1 / 2)) * (16 : ℝ) = ((384 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  unfold textMargin
  dsimp only
  rw [h2, min_eq_right (by norm_num)]
  norm_num

/-- For `e = 1/2` the first distance in Theorem C(d) is `14³` in the bipartite case. For lists with at most 3
members it is `168⁴`. -/
theorem first_distances_half : bipartiteDist (1 / 2) 1 = 2744 ∧ boundedDist 3 (1 / 2) 1 = 796594176 := by
  unfold bipartiteDist boundedDist
  constructor
  · rw [show ((7 : ℝ) / (1 / 2)) ^ 3 ^ 1 = ((2744 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  · rw [show (7 * (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1)) / (1 / 2)) ^ 4 ^ 1 = ((796594176 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast]

/-- Theorem C(a) applies to the two points of Figure 2. The partition into single points passes its
test, so there is a clopen matching. -/
theorem example_two_points : ∃ P, ClopenMatchingOn swapMap Set.univ P := by
  classical
  have hLS : LS swapMap := fun v => ⟨Set.toFinite _, Filter.Eventually.of_forall fun u => by
    simp only [swapMap_dom]
    exact Set.ext fun _ => Iff.rfl⟩
  have hpart : IsCellPartition swapMap (({{false}, {true}} : Finset (Set Bool)) : Set (Set Bool)) := by
    refine ⟨⟨fun h => ?_, fun a => ?_⟩, fun C _ => isClopen_discrete C, fun C _ x _ y _ => ?_⟩
    · rcases Finset.mem_insert.1 (Finset.mem_coe.1 h) with h | h
      · exact (Set.singleton_ne_empty false) h.symm
      · exact (Set.singleton_ne_empty true) (Finset.mem_singleton.1 h).symm
    · refine ⟨{a}, ⟨?_, rfl⟩, ?_⟩
      · cases a <;> simp
      · rintro C ⟨hC, ha⟩
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hC) with rfl | h
        · rw [Set.mem_singleton_iff.1 ha]
        · rw [Finset.mem_singleton] at h
          subst h
          rw [Set.mem_singleton_iff.1 ha]
    · simp only [swapMap_dom]
      exact Set.ext fun _ => Iff.rfl
  exact (theoremC_a_finite swapMap (fun _ b _ => Bool.not_ne_self b) hLS hpart).2 figure2.2

end Example

section OneSide

open Topology

/-- The label that sends the source copy of `ℚ` to the target copy with tag `j`. -/
def toCopy (j : Bool) : PartialHomeomorph (Sheet Bool × ℚ) (Sheet Bool × ℚ) where
  toFun p := (Sheet.target j, p.2)
  invFun p := (Sheet.source, p.2)
  source := {p | p.1 = Sheet.source}
  target := {p | p.1 = Sheet.target j}
  map_source' _ _ := rfl
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨_, x⟩ rfl
    rfl
  right_inv' := by
    rintro ⟨_, x⟩ rfl
    rfl
  continuousOn_toFun := (continuous_const.prodMk continuous_snd).continuousOn
  continuousOn_invFun := (continuous_const.prodMk continuous_snd).continuousOn

/-- All hypotheses of Corollary 2.1 hold when each source has two targets of its own. Theorem A does
not apply, since the targets do not expand. -/
theorem example_targets : ∃ P : Bool → Set (Sheet Bool × ℚ),
    (∀ i, P i ⊆ (toCopy i).source ∧ IsClopen (P i) ∧ IsClopen (toCopy i '' P i)) ∧
      (∀ a ∈ {p : Sheet Bool × ℚ | p.1 = Sheet.source}, ∃! i, a ∈ P i) ∧
      (∀ i j, i ≠ j → Disjoint (toCopy i '' P i) (toCopy j '' P j)) ∧
      IsClopen (⋃ i, toCopy i '' P i) := by
  classical
  refine corollary21_oriented toCopy (fun _ => Set.Subset.rfl)
    (fun i p hp h => Sheet.target_ne i (hp.symm.trans h)) (fun v => ⟨Set.toFinite _, ?_⟩)
    (η := 1) one_pos fun E hE => ?_
  · have h : ∀ᶠ u : Sheet Bool × ℚ in 𝓝 v, u.1 = v.1 :=
      continuous_fst.continuousAt.eventually ((isOpen_discrete {v.1}).mem_nhds rfl)
    filter_upwards [h] with u hu
    ext ⟨i, _ | _⟩
    · change u.1 = Sheet.target i ↔ v.1 = Sheet.target i
      rw [hu]
    · change u.1 = Sheet.source ↔ v.1 = Sheet.source
      rw [hu]
  · have hadj : ∀ p q : Sheet Bool × ℚ, (labelGraph toCopy).Adj p q →
        p.1 = Sheet.source → ∃ j, q = (Sheet.target j, p.2) := by
      rintro p q ⟨_, ⟨j, _, h⟩ | ⟨j, _, h⟩⟩ hp
      · exact ⟨j, h.symm⟩
      · exact absurd ((congrArg Prod.fst h).trans hp) (Sheet.target_ne j)
    have hfin : {y | ∃ x ∈ E, (labelGraph toCopy).Adj x y}.Finite := by
      refine ((E ×ˢ (Finset.univ : Finset Bool)).image
        fun x => (Sheet.target x.2, x.1.2)).finite_toSet.subset ?_
      rintro y ⟨x, hx, hxy⟩
      obtain ⟨j, rfl⟩ := hadj x y hxy (hE x hx)
      exact Finset.mem_coe.2 (Finset.mem_image.2
        ⟨(x, j), Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩, rfl⟩)
    have h1 : (E ×ˢ (Finset.univ : Finset Bool)).card ≤
        {y | ∃ x ∈ E, (labelGraph toCopy).Adj x y}.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      refine Finset.card_le_card_of_injOn (fun x => (Sheet.target x.2, x.1.2)) ?_ ?_
      · intro x hx
        obtain ⟨hx, _⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
        refine Finset.mem_coe.2 (hfin.mem_toFinset.2 ⟨x.1, hx, fun e => ?_, Or.inl ⟨x.2, hE _ hx, rfl⟩⟩)
        exact Sheet.target_ne x.2 ((congrArg Prod.fst e).symm.trans (hE _ hx))
      · intro x hx y hy h
        have hxs := hE _ (Finset.mem_product.1 (Finset.mem_coe.1 hx)).1
        have hys := hE _ (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
        exact Prod.ext (Prod.ext (hxs.trans hys.symm) h4) (Sheet.target_inj h3)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1
    have h2 : (E.card : ℝ) * 2 ≤ {y | ∃ x ∈ E, (labelGraph toCopy).Adj x y}.ncard := by
      exact_mod_cast h1
    linarith

/-- The free group on two letters, as a countable discrete space. -/
def F2 := FreeGroup Bool

namespace F2

instance : TopologicalSpace F2 := ⊥
instance : DiscreteTopology F2 := ⟨rfl⟩
instance : Countable F2 := (FreeGroup.toWord_injective (α := Bool)).countable
instance : MeasurableSpace F2 := ⊤
instance : DiscreteMeasurableSpace F2 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- A point of `F2` as a group element. -/
def val (x : F2) : FreeGroup Bool := x

/-- Left multiplication. -/
def mul (g : FreeGroup Bool) (x : F2) : F2 := (g * x.val : FreeGroup Bool)

end F2

/-- The free group acts on pairs of a group element and a point of `Y`, by left multiplication of the
first entry. -/
instance {Y : Type*} : MulAction (FreeGroup Bool) (F2 × Y) where
  smul g p := (F2.mul g p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1.val) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1.val) rfl

instance {Y : Type*} [MeasurableSpace Y] : MeasurableConstSMul (FreeGroup Bool) (F2 × Y) :=
  ⟨fun g => ((measurable_of_countable (F2.mul g)).comp measurable_fst).prodMk measurable_snd⟩

instance {Y : Type*} [TopologicalSpace Y] : ContinuousConstSMul (FreeGroup Bool) (F2 × Y) :=
  ⟨fun g => ((continuous_of_discreteTopology (f := F2.mul g)).comp continuous_fst).prodMk
    continuous_snd⟩

/-- All hypotheses of the one-sided Borel matching hold on three copies of `F2 × (ℕ → Bool)`, with
two targets for each source. -/
theorem example_one_side : ∃ Y : Set (Sheet Bool × F2 × (ℕ → Bool)), MeasurableSet Y ∧
    IsInvariant (copyGraph Bool ({1} : Finset (FreeGroup Bool))) Y ∧ IsMeagre Yᶜ ∧
    ∃ M, IsBorelMatching (copyGraph Bool ({1} : Finset (FreeGroup Bool))) Y M ∧
      ∀ v ∈ {p : Sheet Bool × F2 × (ℕ → Bool) | p.1 = Sheet.source} ∩ Y, ∃ w, (v, w) ∈ M := by
  have hlf := copyGraph_locFinite (J := Bool) (X := F2 × (ℕ → Bool)) ({1} : Finset (FreeGroup Bool))
  let t : TopologicalSpace (Sheet Bool × F2 × (ℕ → Bool)) := inferInstance
  have hP : ∀ t' ∈ ({t} : Set (TopologicalSpace (Sheet Bool × F2 × (ℕ → Bool)))),
      @PolishSpace _ t' := by
    rintro _ rfl
    exact inferInstanceAs (PolishSpace (Sheet Bool × F2 × (ℕ → Bool)))
  have hB : ∀ t' ∈ ({t} : Set (TopologicalSpace (Sheet Bool × F2 × (ℕ → Bool)))),
      @BorelSpace _ t' _ := by
    rintro _ rfl
    exact inferInstanceAs (BorelSpace (Sheet Bool × F2 × (ℕ → Bool)))
  have hH : ∀ E : Finset (Sheet Bool × F2 × (ℕ → Bool)),
      (∀ x ∈ E, x ∈ {p : Sheet Bool × F2 × (ℕ → Bool) | p.1 = Sheet.source}) →
      (1 + 1) * (E.card : ℝ) ≤
        {y | ∃ x ∈ E, (copyGraph Bool ({1} : Finset (FreeGroup Bool))).Adj x y}.ncard := by
    intro E hE
    have hfin : {y | ∃ x ∈ E, (copyGraph Bool ({1} : Finset (FreeGroup Bool))).Adj x y}.Finite :=
      (E.finite_toSet.biUnion fun x _ => hlf x).subset fun y ⟨x, hx, hxy⟩ =>
        Set.mem_iUnion₂.2 ⟨x, Finset.mem_coe.2 hx, hxy⟩
    have h1 := card_neighbors_of_sources (Finset.mem_singleton_self (1 : FreeGroup Bool))
      (by rw [Fintype.card_bool]) hE (Y := hfin.toFinset)
      fun p hp q hpq => hfin.mem_toFinset.2 ⟨p, hp, hpq⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin] at h1
    have h2 : 2 * (E.card : ℝ) ≤
        {y | ∃ x ∈ E, (copyGraph Bool ({1} : Finset (FreeGroup Bool))).Adj x y}.ncard := by
      exact_mod_cast h1
    linarith
  obtain ⟨Y, hYm, hYi, _, hYt, hM⟩ := theoremB_one_side
    (copyGraph Bool ({1} : Finset (FreeGroup Bool))) (measurableSet_copyGraph _) hlf
    (A := {p | p.1 = Sheet.source})
    ((MeasurableSet.of_discrete (s := ({Sheet.source} : Set (Sheet Bool)))).preimage measurable_fst)
    copyGraph_side (η := 1) one_pos hH (Set.countable_singleton t) hP hB (𝒞 := ∅)
    Set.countable_empty
  exact ⟨Y, hYm, hYi, hYt t rfl, hM⟩

/-- All hypotheses for the Baire paradoxical decompositions hold for the free group on two letters.
Copy `i` of the space keeps the points whose word starts with the inverse of letter `i`, and all other
points are moved by letter `i`. -/
theorem example_free_group :
    ∃ (S : Finset (FreeGroup Bool)) (P : FreeGroup Bool → Fin 2 → Set (F2 × (ℕ → Bool))),
      (∀ s j, BaireMeasurableSet (P s j) ∧ BaireMeasurableSet ((fun x => s • x) '' P s j)) ∧
      IsDecomposition S P := by
  classical
  let a : Fin 2 → Bool := fun i => decide (i = 1)
  have ha : Function.Injective a := by decide
  let g : Fin 2 → FreeGroup Bool := fun i => FreeGroup.mk [(a i, true)]
  let f : Fin 2 × F2 × (ℕ → Bool) → F2 × (ℕ → Bool) := fun p =>
    if p.2.1.val ∈ FreeGroup.startsWith (a p.1, false) then p.2 else g p.1 • p.2
  -- the first letter of the image
  have h1 : ∀ p : Fin 2 × F2 × (ℕ → Bool),
      p.2.1.val ∈ FreeGroup.startsWith (a p.1, false) →
      f p = p.2 ∧ (f p).1.val ∈ FreeGroup.startsWith (a p.1, false) := by
    intro p hp
    have h : f p = p.2 := if_pos hp
    rw [h]
    exact ⟨rfl, hp⟩
  have h2 : ∀ p : Fin 2 × F2 × (ℕ → Bool),
      p.2.1.val ∉ FreeGroup.startsWith (a p.1, false) →
      f p = g p.1 • p.2 ∧ (f p).1.val ∈ FreeGroup.startsWith (a p.1, true) := by
    intro p hp
    have h : f p = g p.1 • p.2 := if_neg hp
    rw [h]
    exact ⟨rfl, FreeGroup.startsWith_mk_mul (w := (a p.1, true)) _ hp⟩
  have h3 : ∀ {x : FreeGroup Bool} {w w' : Bool × Bool}, x ∈ FreeGroup.startsWith w →
      x ∈ FreeGroup.startsWith w' → w = w' := by
    intro x w w' hw hw'
    by_contra h
    exact Set.disjoint_left.1 (FreeGroup.startsWith.disjoint_iff_ne.2 h) hw hw'
  have hf : Function.Injective f := by
    intro p q hpq
    by_cases hp : p.2.1.val ∈ FreeGroup.startsWith (a p.1, false) <;>
      by_cases hq : q.2.1.val ∈ FreeGroup.startsWith (a q.1, false)
    · obtain ⟨h4, h5⟩ := h1 p hp
      obtain ⟨h6, h7⟩ := h1 q hq
      rw [hpq] at h5
      exact Prod.ext (ha (congrArg Prod.fst (h3 h5 h7))) (h4.symm.trans (hpq.trans h6))
    · obtain ⟨_, h5⟩ := h1 p hp
      obtain ⟨_, h7⟩ := h2 q hq
      rw [hpq] at h5
      exact Bool.noConfusion (congrArg Prod.snd (h3 h5 h7))
    · obtain ⟨_, h5⟩ := h2 p hp
      obtain ⟨_, h7⟩ := h1 q hq
      rw [hpq] at h5
      exact Bool.noConfusion (congrArg Prod.snd (h3 h5 h7))
    · obtain ⟨h4, h5⟩ := h2 p hp
      obtain ⟨h6, h7⟩ := h2 q hq
      rw [hpq] at h5
      have h8 : p.1 = q.1 := ha (congrArg Prod.fst (h3 h5 h7))
      have h9 : g q.1 • p.2 = g q.1 • q.2 := by
        rw [← h6, ← hpq, h4, h8]
      exact Prod.ext h8 (MulAction.injective _ h9)
  refine baire_paradox (S₀ := {1, g 0, g 1}) hf (fun p => ?_) le_rfl
  by_cases hp : p.2.1.val ∈ FreeGroup.startsWith (a p.1, false)
  · exact ⟨1, Finset.mem_insert_self _ _, by rw [(h1 p hp).1, one_smul]⟩
  · refine ⟨g p.1, ?_, (h2 p hp).1⟩
    have h4 : p.1 = 0 ∨ p.1 = 1 := by
      have h5 := p.1.isLt
      omega
    rcases h4 with h4 | h4
    · rw [h4]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [h4]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end OneSide

section Section8

open scoped Pointwise

/-- The free group on two letters is not amenable, because it has a decomposition into two copies of a
space on which it acts. -/
theorem free_group_not_amenable : ¬IsAmenable (FreeGroup Bool) := by
  obtain ⟨S, P, _, hD⟩ := example_free_group
  haveI : Nonempty (F2 × (ℕ → Bool)) := ⟨((1 : FreeGroup Bool), fun _ => false)⟩
  exact fun h => corollary82_amenable h le_rfl S P hD

/-- Corollary 8.2 gives clopen decompositions of `F2 × ℚ` into any number of copies. This space is
countable and has no isolated points. -/
theorem example_clopen_copies {m : ℕ} (hm : 2 ≤ m) :
    ∃ (S : Finset (FreeGroup Bool)) (P : FreeGroup Bool → Fin m → Set (F2 × ℚ)),
      IsDecomposition S P ∧ ∀ s j, IsClopen (P s j) := by
  obtain ⟨S, _, _, h⟩ := corollary82_nonamenable.{0, 0} free_group_not_amenable hm
  obtain ⟨P, hP⟩ := h (F2 × ℚ) fun g p hp => mul_eq_right.1
    (show g * p.1.val = p.1.val from congrArg Prod.fst hp)
  exact ⟨S, P, hP⟩

/-- The integers are amenable, because long intervals do not expand. So the second half of
Corollary 8.2 applies to them. -/
theorem int_amenable : IsAmenable (Multiplicative ℤ) := by
  classical
  by_contra h
  obtain ⟨S, ε, hε, hS⟩ := exists_expansion h
  -- all moves are at most `K`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ s ∈ S, |Multiplicative.toAdd s| ≤ K := by
    refine ⟨∑ s ∈ S, (Multiplicative.toAdd s).natAbs, fun s hs => ?_⟩
    have h1 := Finset.single_le_sum (f := fun s => (Multiplicative.toAdd s).natAbs)
      (fun _ _ => Nat.zero_le _) hs
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (K : ℝ) / ε)
  let F : Finset (Multiplicative ℤ) :=
    (Finset.Ico (0 : ℤ) n).map Multiplicative.ofAdd.toEmbedding
  have hF : F.card = n := by simp [F]
  have h1 : S • F ⊆ (Finset.Ico (-K : ℤ) (n + K)).map Multiplicative.ofAdd.toEmbedding := by
    intro y hy
    obtain ⟨s, hs, x, hx, rfl⟩ := Finset.mem_smul.1 hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    have h2 := abs_le.1 (hK s hs)
    have h3 := Finset.mem_Ico.1 ha
    exact Finset.mem_map.2 ⟨Multiplicative.toAdd s + a, Finset.mem_Ico.2 (by omega), rfl⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_map, Int.card_Ico] at h2
  have h3 : ((S • F).card : ℝ) ≤ n + 2 * K := by
    have h4 : (S • F).card ≤ n + 2 * K := by omega
    exact_mod_cast h4
  have h4 := (hS F).trans h3
  rw [hF] at h4
  rw [div_lt_iff₀ hε] at hn
  linarith

/-- By Corollary 8.3 there is no invariant mean on the bounded continuous functions on `F2 × ℚ`. -/
theorem example_no_mean : ¬HasInvariantMean (FreeGroup Bool) (F2 × ℚ) := by
  intro h
  haveI : Nonempty (F2 × ℚ) := ⟨((1 : FreeGroup Bool), 0)⟩
  have h1 : HasInvariantProb (FreeGroup Bool) (Set.univ : Set (Set (F2 × ℚ))) ↔
      HasInvariantMean (FreeGroup Bool) (F2 × ℚ) := corollary83.out 1 3
  exact free_group_not_amenable ((corollary83_free fun g p hp => mul_eq_right.1
    (show g * p.1.val = p.1.val from congrArg Prod.fst hp)).1 (h1.2 h))

/-- There is an invariant mean on the bounded functions on the integers. -/
theorem example_int_mean : HasInvariantMean (Multiplicative ℤ) (Multiplicative ℤ) :=
  invariantMean_iff_amenable.2 int_amenable

/-- Corollary 8.4 applies to the whole space `F2 × ℚ` and the complement of the fiber over the
identity. Two translates of the complement cover the space. -/
theorem example_equidecomposable : Equidecomposable (FreeGroup Bool) {E | IsClopen E}
    (Set.univ : Set (F2 × ℚ)) {p | p.1.val ≠ 1} := by
  have hpar : Paradoxical (FreeGroup Bool) (Set.univ : Set (F2 × ℚ)) := by
    obtain ⟨S, P, hP, _⟩ := example_clopen_copies le_rfl
    exact hP.paradoxical
  have hQ : IsClopen {p : F2 × ℚ | p.1.val ≠ 1} :=
    (isClopen_discrete {x : F2 | x.val ≠ 1}).preimage continuous_fst
  have h : ((∃ T : Finset (FreeGroup Bool), (Set.univ : Set (F2 × ℚ)) ⊆
        ⋃ t ∈ T, (fun x => t • x) '' {p | p.1.val ≠ 1}) ∧
      ∃ U : Finset (FreeGroup Bool), {p : F2 × ℚ | p.1.val ≠ 1} ⊆
        ⋃ u ∈ U, (fun x => u • x) '' Set.univ) ↔
      Equidecomposable (FreeGroup Bool) {E | IsClopen E} (Set.univ : Set (F2 × ℚ))
        {p | p.1.val ≠ 1} := (corollary84 isClopen_univ hQ hpar).out 3 2
  refine h.1 ⟨⟨{1, FreeGroup.of true}, fun p _ => ?_⟩, ⟨{1}, fun p _ => ?_⟩⟩
  · by_cases hp : p.1.val = 1
    · refine Set.mem_iUnion₂.2 ⟨FreeGroup.of true, by simp, (FreeGroup.of true)⁻¹ • p, ?_,
        smul_inv_smul _ _⟩
      change (FreeGroup.of true)⁻¹ * p.1.val ≠ 1
      rw [hp, mul_one]
      exact inv_ne_one.2 (FreeGroup.of_ne_one true)
    · exact Set.mem_iUnion₂.2 ⟨1, by simp, p, hp, one_smul _ _⟩
  · exact Set.mem_iUnion₂.2 ⟨1, by simp, p, trivial, one_smul _ _⟩

/-- **The point of Section 8.5.** The hypotheses of Corollary 8.5 hold for the two free generators and
their inverses, on the space of the example at the end of the section. So the graph has a clopen
matching along the generators. Its components are trees. But no clopen set contains exactly one end of every
edge. -/
theorem example_generators :
    (∃ P : FreeGroup Bool → Set (TailSpace (FreeGroup.of true)), (∀ s, IsClopen (P s)) ∧
      ∀ x, ∃! p : FreeGroup Bool × Bool, p.1 ∈ freeGenerators ∧ x ∈ movePiece P p) ∧
    (generatorGraph (TailSpace (FreeGroup.of true)) freeGenerators).IsAcyclic ∧
    ¬∃ A : Set (TailSpace (FreeGroup.of true)), IsClopen A ∧
      ∀ s ∈ freeGenerators, ∀ x, x ∈ A ↔ s • x ∉ A := by
  have hcount : Countable (FreeGroup Bool) := (FreeGroup.toWord_injective (α := Bool)).countable
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := example85 (a := (FreeGroup.of true : FreeGroup Bool))
    of_pow_injective
  refine ⟨corollary85 free_group_not_amenable h5 ?_ ?_ ?_, isAcyclic_freeGenerators h5, fun ⟨A, hA, h⟩ =>
    h6 ⟨A, hA, h _ (by simp [freeGenerators])⟩⟩
  · have h7 : ∀ b : Bool, (1 : FreeGroup Bool) ≠ FreeGroup.of b := fun b =>
      (FreeGroup.of_ne_one b).symm
    have h8 : ∀ b : Bool, (1 : FreeGroup Bool) ≠ (FreeGroup.of b)⁻¹ := fun b =>
      (inv_ne_one.2 (FreeGroup.of_ne_one b)).symm
    simp [freeGenerators, h7, h8]
  · intro s hs
    simp only [freeGenerators, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  · refine top_le_iff.1 ?_
    rw [← FreeGroup.closure_range_of]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨_ | _, rfl⟩ <;> simp [freeGenerators]

end Section8

section Section9

/-- Theorem 9.5 applies to the one-point compactification of the free group and the points of the group.
Its extension has a clopen decomposition into two copies. -/
theorem example_free_group_compact : ∃ (S : Finset (FreeGroup Bool))
    (Q : FreeGroup Bool → Fin 2 → Set (Fine groupPoints)), IsDecomposition S Q ∧
      ∀ s j, IsClopen (Q s j) := by
  haveI : Countable (FreeGroup Bool) := (FreeGroup.toWord_injective (α := Bool)).countable
  exact (example_compact_copies (D := groupPoints) (Set.countable_range _) CodeSpace.denseRange_lift
    free_group_not_amenable free_groupPoints).2.2 2 le_rfl

/-- Apply Proposition 9.4 to the nonempty second subspace. The tuple obtained by
density need not be the particular tuple witnessing nonemptiness. -/
theorem example94_generic_noInvariant :
    ∃ h : branchSides.Tuples, branchSides.IsForest h ∧ ¬branchSides.HasInvariantProb h ∧
      branchSides.MatchingsSuffice h := by
  have : Nonempty {h : branchSides.Tuples | branchSides.IsForest h ∧ ¬branchSides.HasInvariantProb h} :=
    ⟨⟨branchTuple, example94_noInvariant.1, example94_noInvariant.2.1⟩⟩
  obtain ⟨𝒢, _, hd, h𝒢⟩ := branchSides.proposition94_noInvariant
  obtain ⟨h, hh⟩ := hd.nonempty
  exact ⟨h.1, h.2.1, h.2.2, h𝒢 h hh⟩

end Section9

end Paper1

#print axioms Paper1.theoremO
#print axioms Paper1.theoremA
#print axioms Paper1.theoremO_definition11
#print axioms Paper1.theoremC_a
#print axioms Paper1.theoremC_a_finite
#print axioms Paper1.theoremC_a_compact
#print axioms Paper1.exists_refining_partitions
#print axioms Paper1.card_selections_eq_coeff
#print axioms Paper1.passesTest_iff_coeff_pos
#print axioms Paper1.figure1_components
#print axioms Paper1.figure1
#print axioms Paper1.figure2
#print axioms Paper1.figure2_polynomial
#print axioms Paper1.theoremC_b
#print axioms Paper1.theoremC_b_everywhere
#print axioms Paper1.theoremC_b_dense
#print axioms Paper1.theoremC_b_baire
#print axioms Paper1.theoremC_b_extremallyDisconnected
#print axioms Paper1.theoremO_of_theoremC_b
#print axioms Paper1.theoremC_c
#print axioms Paper1.theoremC_c_general
#print axioms Paper1.two_le_cutoff
#print axioms Paper1.theoremC_c_clopen
#print axioms Paper1.theoremC_c_everywhere
#print axioms Paper1.theoremC_c_quadratic
#print axioms Paper1.return_bound_of_fixing
#print axioms Paper1.return_bound_of_stabilizer
#print axioms Paper1.return_bound_of_free
#print axioms Paper1.example65
#print axioms Paper1.example66
#print axioms Paper1.fixed_distance_fails
#print axioms Paper1.example65_first_letter
#print axioms Paper1.exists_one_space
#print axioms Paper1.proposition62
#print axioms Paper1.Boundary.cancellation
#print axioms Paper1.exists_wordFamily
#print axioms Paper1.WordFamily.orbit_iff
#print axioms Paper1.WordFamily.two_mul_le_norm
#print axioms Paper1.exists_clopenCover
#print axioms Paper1.card_moves_of_free
#print axioms Paper1.hallOn_sheetGraph
#print axioms Paper1.exists_notMem_of_tail
#print axioms Paper1.ClopenCover.not_covered
#print axioms Paper1.ClopenCover.constant_of_eq
#print axioms Paper1.ClopenCover.constant_or_injOn
#print axioms Paper1.ClopenCover.constant_of_countable
#print axioms Paper1.exists_finite_cover
#print axioms Paper1.not_matching_of_invariant
#print axioms Paper1.theoremC_d_bipartite
#print axioms Paper1.theoremC_d_bounded
#print axioms Paper1.theoremC_d_transversals
#print axioms Paper1.theoremC_d_bipartite_text
#print axioms Paper1.theoremC_d_bounded_text
#print axioms Paper1.everywhere_of_cover
#print axioms Paper1.theoremB
#print axioms Paper1.theoremB_mathlib
#print axioms Paper1.theoremB_first_proof
#print axioms Paper1.exists_involution_labels
#print axioms Paper1.theoremB_direct
#print axioms Paper1.IsPresentation.direct_step3
#print axioms Paper1.IsPresentation.exists_borel_choice
#print axioms Paper1.removal_lemma
#print axioms Paper1.corollary21
#print axioms Paper1.corollary21_oriented
#print axioms Paper1.theoremB_hall
#print axioms Paper1.theoremB_one_side
#print axioms Paper1.baire_paradox
#print axioms Paper1.baire_decomposition
#print axioms Paper1.clopen_decomposition
#print axioms Paper1.isFreeAction_iff
#print axioms Paper1.exists_almost_invariant
#print axioms Paper1.theorem81
#print axioms Paper1.corollary82_nonamenable
#print axioms Paper1.corollary82_amenable
#print axioms Paper1.corollary83
#print axioms Paper1.corollary83_free
#print axioms Paper1.invariantMean_iff_amenable
#print axioms Paper1.corollary84
#print axioms Paper1.corollary85
#print axioms Paper1.corollary85_involution
#print axioms Paper1.ncard_boundary
#print axioms Paper1.ncard_neighbors_generatorGraph
#print axioms Paper1.exists_isoperimetric
#print axioms Paper1.triangle85
#print axioms Paper1.isAcyclic_freeGenerators
#print axioms Paper1.example85
#print axioms Paper1.theorem91
#print axioms Paper1.theorem91_minimal
#print axioms Paper1.theorem91_measured
#print axioms Paper1.Act.ExtensionsSuffice.of_type
#print axioms Paper1.Act.ExtensionsSuffice.of_dense
#print axioms Paper1.Act.solutionsSuffice_iff
#print axioms Paper1.exists_cover_of_side
#print axioms Paper1.corollary92
#print axioms Paper1.corollary93
#print axioms Paper1.corollary93_pieces
#print axioms Paper1.corollary93_free
#print axioms Paper1.pieceNumber_of_free
#print axioms Paper1.injective_lift_conjugate
#print axioms Paper1.isDecomposition_iff_isCopies
#print axioms Paper1.IsCopies.isDecomposition
#print axioms Paper1.pieceNumber_eq_iInf_lists
#print axioms Paper1.SideData.proposition94
#print axioms Paper1.SideData.proposition94_forest
#print axioms Paper1.SideData.proposition94_noInvariant
#print axioms Paper1.SideData.proposition94_regular
#print axioms Paper1.SideData.exists_generic_tuples
#print axioms Paper1.SideData.exists_generic_hall
#print axioms Paper1.SideData.isForest_iff
#print axioms Paper1.SideData.IsForest.card_add_components_le
#print axioms Paper1.SideData.IsForest.hall
#print axioms Paper1.SideData.IsForest.ncard_neighbors
#print axioms Paper1.SideData.invariant_iff
#print axioms Paper1.SideData.tendsto_iff_uniform
#print axioms Paper1.SideData.isClosedEmbedding_action
#print axioms Paper1.isGδ_minimalActions
#print axioms Paper1.isClosed_measuredActions
#print axioms Paper1.Fine.isEmbedding_lift
#print axioms Paper1.Fine.exists_eq_coord
#print axioms Paper1.theorem95
#print axioms Paper1.IsFineExtension.tutte_full
#print axioms Paper1.IsFineExtension.hall_one_side_full
#print axioms Paper1.IsFineExtension.hall_both_sides_full
#print axioms Paper1.IsFineExtension.singleton_fibers_generic
#print axioms Paper1.IsFineExtension.base_systems
#print axioms Paper1.IsFineExtension.of_extension
#print axioms Paper1.Presentation.descends_iff
#print axioms Paper1.example96
#print axioms Paper1.lemma51
#print axioms Paper1.lemma61
#print axioms Paper1.example_rat
#print axioms Paper1.example_cantor
#print axioms Paper1.example_borel
#print axioms Paper1.example_baire
#print axioms Paper1.example_two_points
#print axioms Paper1.example_closed_bipartite
#print axioms Paper1.example_closed_bounded
#print axioms Paper1.example_closed_bipartite_text
#print axioms Paper1.example_closed_bounded_text
#print axioms Paper1.bipartiteMargin_half
#print axioms Paper1.boundedMargin_half_three
#print axioms Paper1.textMargin_half_three
#print axioms Paper1.first_distances_half
#print axioms Paper1.example_targets
#print axioms Paper1.example_one_side
#print axioms Paper1.example_free_group
#print axioms Paper1.free_group_not_amenable
#print axioms Paper1.example_clopen_copies
#print axioms Paper1.int_amenable
#print axioms Paper1.example_no_mean
#print axioms Paper1.example_int_mean
#print axioms Paper1.example_equidecomposable
#print axioms Paper1.example_generators
#print axioms Paper1.example91
#print axioms Paper1.example91_generic
#print axioms Paper1.example91_system
#print axioms Paper1.example92
#print axioms Paper1.example93
#print axioms Paper1.example94
#print axioms Paper1.example_adic_extension
#print axioms Paper1.example_compact_copies
#print axioms Paper1.example_free_group_compact
#print axioms Paper1.local_removal
#print axioms Paper1.lemma41_statement
#print axioms Paper1.lemma41
#print axioms Paper1.lemma41_general
#print axioms Paper1.lemma41_bounded
#print axioms Paper1.lemma41_bipartite
#print axioms Paper1.textMargin_anti
#print axioms Paper1.closed_le_textMargin
#print axioms Paper1.lemma31
#print axioms Paper1.lemma32
#print axioms Paper1.exists_rays_and_bounded_pairs
#print axioms Paper1.lemma33
#print axioms Paper1.exists_earDecomposition
#print axioms Paper1.isClosed_ball
#print axioms Paper1.isClopen_ball
#print axioms Paper1.T_induce_iff
#print axioms Paper1.T_one_iff_allOdd
#print axioms Paper1.T_iff_allOdd
#print axioms Paper1.isClopen_wordMap
#print axioms Paper1.wordsAt_locally_constant
#print axioms Paper1.ClopenMatchingOn.exists_choice
#print axioms Paper1.IsSignedChoice.clopenMatchingOn
#print axioms Paper1.IsSignedChoice.exists_involution
#print axioms Paper1.walk_example
#print axioms Paper1.ncard_neighbors_of_isAcyclic
#print axioms Paper1.le_ncard_neighbors_of_isAcyclic
#print axioms Paper1.tutteMargin_of_hallMargin
#print axioms Paper1.hallMargin_of_tutteMargin
#print axioms Paper1.exists_final_stage
#print axioms Paper1.exists_bounded_pairs
#print axioms Paper1.exists_matching_of_tutte
#print axioms Paper1.exists_matching_of_hall
#print axioms Paper1.exists_matching_of_hall_both
#print axioms Paper1.exists_presentation
#print axioms Paper1.nonempty_homeomorph
#print axioms Paper1.card_le_cut
#print axioms Paper1.generator_tutteMargin
#print axioms Paper1.borelSeparated_of_analytic
#print axioms Paper1.Printed.theoremB
#print axioms Paper1.Printed.theoremC_a
#print axioms Paper1.Printed.theoremC_a_finite
#print axioms Paper1.Printed.theoremC_a_compact
#print axioms Paper1.Printed.lemma41
#print axioms Paper1.Printed.theorem81
#print axioms Paper1.Printed.corollary82_nonamenable
#print axioms Paper1.Printed.corollary83
#print axioms Paper1.Printed.corollary84
#print axioms Paper1.Printed.corollary85
#print axioms Paper1.Printed.corollary85_involution
#print axioms Paper1.Printed.corollary93_pieces
#print axioms Paper1.Printed.theorem95
#print axioms Paper1.CutoffExample.small_exempt
#print axioms Paper1.CutoffExample.at_boundary
#print axioms Paper1.two_requests
#print axioms Paper1.free_triangle
#print axioms Paper1.isClosed_ball_rel
#print axioms Paper1.ClopenMatchingOn.ambient_cover
#print axioms Paper1.IsMatchingCover.clopenMatchingOn
#print axioms Paper1.SideData.matchable_iff
#print axioms Paper1.SideData.isOpen_clopenMatchingOn
#print axioms Paper1.prescribed_orbits
#print axioms Paper1.of_pow_injective
#print axioms Paper1.many_relative_clopens
#print axioms Paper1.example94_noInvariant
#print axioms Paper1.example94_generic_noInvariant
