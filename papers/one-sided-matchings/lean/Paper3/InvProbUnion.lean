import Paper3.Basic
import Paper3.Loads
import Paper3.Necessity
import Paper3.TreeSpace
import Paper3.FiniteObs
import Paper3.EdgeGames
import Paper3.TableElimination
import Paper3.PartialForests
import Paper3.TreeMarkov
import Paper3.AssemblyBase
import Paper3.Theorem1

/-!
# Paper 3, §9: What changes with invariant probability? (Theorem 8 & Corollary 9)

Formalizes Section 9 of *Borel Perfect Matchings Without Clopen Coverage of Either Side*:
1. Disjoint clopen union `ColorGraph.sum` of two colored bipartite graphs, preserving
   `IsCantor`, `IsForest`, `Regular d`, intersecting all six spectra, and supporting
   convex combinations of `InvariantProb` (including mass-zero extension and full-support
   average).
2. Bridge from `TreeMarkov.BalancedStars` (of total weight 1) to `ColorGraph.InvariantProb`,
   plus countable `2^{-(n+1)}` convex combinations `InvariantProb.tsumPowHalf`.
3. **§9.1 (`theorem8`)**: Exact iff characterization of `(C, C₀, C₁, B₀, B₁, B)` on `d`-regular
   `(d + 1)`-colored Cantor forests carrying an invariant probability on clopens (dropping
   minimality removes exactly the finite-complement requirements from Theorem 1).
4. **§9.2 (`clopenSide_eq_clopenPerfect_of_fullSupport` & `corollary9`)**:
   - Full-support invariant probability forces `C = C₀ = C₁`.
   - For any additive submonoids `d ∈ M ≤ S`, realizes `C = C₀ = C₁ = M` and `B = B₀ = B₁ = S`
     on a `d`-regular `(d + 1)`-colored Cantor forest with a full-support invariant probability.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### 1. Disjoint union `ColorGraph.sum` and spectrum intersection -/

section DisjointUnion

variable {V₁ V₂ I : Type*} [TopologicalSpace V₁] [TopologicalSpace V₂]

/-- Disjoint clopen union of two `ColorGraph`s over the same color alphabet `I`. -/
def ColorGraph.sum (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) : ColorGraph (V₁ ⊕ V₂) I where
  side := Sum.elim G₁.side G₂.side
  side_lc := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro (x | y)
    · obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (G₁.side_lc.eventually_eq x)
      refine Filter.mem_of_superset ((IsOpenEmbedding.inl.isOpenMap U hUopen).mem_nhds ⟨x, hxU, rfl⟩) ?_
      rintro _ ⟨x', hx', rfl⟩; exact hUsub hx'
    · obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp (G₂.side_lc.eventually_eq y)
      refine Filter.mem_of_superset ((IsOpenEmbedding.inr.isOpenMap U hUopen).mem_nhds ⟨y, hyU, rfl⟩) ?_
      rintro _ ⟨y', hy', rfl⟩; exact hUsub hy'
  active i := Sum.inl '' G₁.active i ∪ Sum.inr '' G₂.active i
  active_clopen i :=
    ⟨(IsClosedEmbedding.inl.isClosedMap _ (G₁.active_clopen i).isClosed).union
      (IsClosedEmbedding.inr.isClosedMap _ (G₂.active_clopen i).isClosed),
     (IsOpenEmbedding.inl.isOpenMap _ (G₁.active_clopen i).isOpen).union
      (IsOpenEmbedding.inr.isOpenMap _ (G₂.active_clopen i).isOpen)⟩
  turn i := Homeomorph.sumCongr (G₁.turn i) (G₂.turn i)
  invol i := by
    rintro (x | y)
    · exact congrArg Sum.inl (G₁.invol i x)
    · exact congrArg Sum.inr (G₂.invol i y)
  stays i := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inl ⟨G₁.turn i x, G₁.stays i x hx, rfl⟩
    · exact Or.inr ⟨G₂.turn i y, G₂.stays i y hy, rfl⟩
  changes i := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact G₁.changes i x hx
    · exact G₂.changes i y hy
  unique := by
    rintro (x | y) i j hi hj heq
    · have hi' : x ∈ G₁.active i := by
        rcases hi with ⟨x', hx', h⟩ | ⟨_, _, h⟩
        · exact Sum.inl.inj h ▸ hx'
        · cases h
      have hj' : x ∈ G₁.active j := by
        rcases hj with ⟨x', hx', h⟩ | ⟨_, _, h⟩
        · exact Sum.inl.inj h ▸ hx'
        · cases h
      exact G₁.unique x i j hi' hj' (Sum.inl.inj heq)
    · have hi' : y ∈ G₂.active i := by
        rcases hi with ⟨_, _, h⟩ | ⟨y', hy', h⟩
        · cases h
        · exact Sum.inr.inj h ▸ hy'
      have hj' : y ∈ G₂.active j := by
        rcases hj with ⟨_, _, h⟩ | ⟨y', hy', h⟩
        · cases h
        · exact Sum.inr.inj h ▸ hy'
      exact G₂.unique y i j hi' hj' (Sum.inr.inj heq)

theorem ColorGraph.sum_active_inl (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) (i : I) (x : V₁) :
    Sum.inl x ∈ (G₁.sum G₂).active i ↔ x ∈ G₁.active i := by
  simp [ColorGraph.sum]

theorem ColorGraph.sum_active_inr (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) (i : I) (y : V₂) :
    Sum.inr y ∈ (G₁.sum G₂).active i ↔ y ∈ G₂.active i := by
  simp [ColorGraph.sum]

theorem ColorGraph.sum_adj_iff (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) :
    ∀ u v : V₁ ⊕ V₂, (G₁.sum G₂).toSimpleGraph.Adj u v ↔
      (∃ x x', u = Sum.inl x ∧ v = Sum.inl x' ∧ G₁.toSimpleGraph.Adj x x') ∨
      (∃ y y', u = Sum.inr y ∧ v = Sum.inr y' ∧ G₂.toSimpleGraph.Adj y y') := by
  rintro (x | y) (x' | y')
  · constructor
    · rintro ⟨i, hi, heq⟩
      exact Or.inl ⟨x, x', rfl, rfl, i, (G₁.sum_active_inl G₂ i x).mp hi, Sum.inl.inj heq⟩
    · rintro (⟨_, _, h1, h2, i, hi, heq⟩ | ⟨_, _, h1, _, _⟩)
      · cases h1; cases h2
        exact ⟨i, (G₁.sum_active_inl G₂ i x).mpr hi, congrArg Sum.inl heq⟩
      · cases h1
  · constructor
    · rintro ⟨i, _, heq⟩; cases heq
    · rintro (⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _, _⟩)
      · cases h2
      · cases h1
  · constructor
    · rintro ⟨i, _, heq⟩; cases heq
    · rintro (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h2, _⟩)
      · cases h1
      · cases h2
  · constructor
    · rintro ⟨i, hi, heq⟩
      exact Or.inr ⟨y, y', rfl, rfl, i, (G₁.sum_active_inr G₂ i y).mp hi, Sum.inr.inj heq⟩
    · rintro (⟨_, _, h1, _, _⟩ | ⟨_, _, h1, h2, i, hi, heq⟩)
      · cases h1
      · cases h1; cases h2
        exact ⟨i, (G₁.sum_active_inr G₂ i y).mpr hi, congrArg Sum.inr heq⟩

theorem ColorGraph.sum_isForest {G₁ : ColorGraph V₁ I} {G₂ : ColorGraph V₂ I}
    (h₁ : G₁.IsForest) (h₂ : G₂.IsForest) : (G₁.sum G₂).IsForest := by
  -- Map any walk starting at `Sum.inl x` (resp. `Sum.inr y`) back into `G₁` (resp. `G₂`),
  -- preserving `support` modulo `Sum.inl` / `Sum.inr`.
  have hL : ∀ {u v : V₁ ⊕ V₂} (p : (G₁.sum G₂).toSimpleGraph.Walk u v) (x : V₁),
      u = Sum.inl x → ∃ (y : V₁) (hv : v = Sum.inl y) (q : G₁.toSimpleGraph.Walk x y),
        p.support = q.support.map Sum.inl := by
    intro u v p
    induction p with
    | nil =>
      intro x hx; subst hx
      exact ⟨x, rfl, .nil, rfl⟩
    | @cons a b c hab rest ih =>
      intro x hax; subst hax
      rcases (G₁.sum_adj_iff G₂ _ _).mp hab with ⟨_, x', h1, h2, hG1⟩ | ⟨_, _, h1, _, _⟩
      · cases h1; subst h2
        obtain ⟨y, hy, q, hsupp⟩ := ih x' rfl
        exact ⟨y, hy, .cons hG1 q, by simp [hsupp]⟩
      · cases h1
  have hR : ∀ {u v : V₁ ⊕ V₂} (p : (G₁.sum G₂).toSimpleGraph.Walk u v) (x : V₂),
      u = Sum.inr x → ∃ (y : V₂) (hv : v = Sum.inr y) (q : G₂.toSimpleGraph.Walk x y),
        p.support = q.support.map Sum.inr := by
    intro u v p
    induction p with
    | nil =>
      intro x hx; subst hx
      exact ⟨x, rfl, .nil, rfl⟩
    | @cons a b c hab rest ih =>
      intro x hax; subst hax
      rcases (G₁.sum_adj_iff G₂ _ _).mp hab with ⟨_, _, h1, _, _⟩ | ⟨_, x', h1, h2, hG2⟩
      · cases h1
      · cases h1; subst h2
        obtain ⟨y, hy, q, hsupp⟩ := ih x' rfl
        exact ⟨y, hy, .cons hG2 q, by simp [hsupp]⟩
  rintro (x | y) p hcyc
  · obtain ⟨x', hx', q, hsupp⟩ := hL p x rfl
    have hxx : x' = x := Sum.inl.inj hx'.symm
    subst hxx
    have hq_cyc : q.IsCycle := by
      have hlen : 3 ≤ q.length := by
        have h1 := hcyc.three_le_length
        have h2 : p.support.length = q.support.length := by rw [hsupp, List.length_map]
        simp only [SimpleGraph.Walk.length_support] at h2; omega
      have hnd : q.support.tail.Nodup := by
        have hpnd := hcyc.support_nodup
        rw [hsupp, ← List.map_tail] at hpnd
        exact hpnd.of_map Sum.inl
      refine ⟨⟨⟨?_⟩, fun hnil => by rw [hnil] at hlen; simp at hlen⟩, hnd⟩
      have h1 := hcyc.isTrail.edges_nodup
      have hEq : p.edges = q.edges.map (Sym2.map Sum.inl) := by
        clear hcyc hlen hnd h1
        have hmap : ∀ {u v : V₁ ⊕ V₂} (w : (G₁.sum G₂).toSimpleGraph.Walk u v)
            (a b : V₁) (ha : u = Sum.inl a) (hb : v = Sum.inl b)
            (r : G₁.toSimpleGraph.Walk a b),
            w.support = r.support.map Sum.inl → w.edges = r.edges.map (Sym2.map Sum.inl) := by
          intro u v w; induction w with
          | nil =>
            intro a b ha hb r hs
            cases r with
            | nil => rfl
            | cons _ _ => simp [SimpleGraph.Walk.support] at hs
          | @cons u1 u2 u3 h12 w' ihw =>
            intro a b ha hb r hs
            cases r with
            | nil => simp [SimpleGraph.Walk.support] at hs
            | @cons a1 a2 a3 hr12 r' =>
              simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at hs
              have h2 : u2 = Sum.inl a2 := by
                have hhead := congrArg List.head? hs.2
                cases w' <;> cases r' <;> simp at hhead <;> exact hhead
              simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.cons.injEq]
              exact ⟨by rw [ha, h2]; rfl, ihw a2 b h2 hb r' hs.2⟩
        exact hmap p x' x' rfl rfl q hsupp
      rw [hEq] at h1
      exact h1.of_map _
    exact h₁ q hq_cyc
  · obtain ⟨y', hy', q, hsupp⟩ := hR p y rfl
    have hyy : y' = y := Sum.inr.inj hy'.symm
    subst hyy
    have hq_cyc : q.IsCycle := by
      have hlen : 3 ≤ q.length := by
        have h1 := hcyc.three_le_length
        have h2 : p.support.length = q.support.length := by rw [hsupp, List.length_map]
        simp only [SimpleGraph.Walk.length_support] at h2; omega
      have hnd : q.support.tail.Nodup := by
        have hpnd := hcyc.support_nodup
        rw [hsupp, ← List.map_tail] at hpnd
        exact hpnd.of_map Sum.inr
      refine ⟨⟨⟨?_⟩, fun hnil => by rw [hnil] at hlen; simp at hlen⟩, hnd⟩
      have h1 := hcyc.isTrail.edges_nodup
      have hEq : p.edges = q.edges.map (Sym2.map Sum.inr) := by
        clear hcyc hlen hnd h1
        have hmap : ∀ {u v : V₁ ⊕ V₂} (w : (G₁.sum G₂).toSimpleGraph.Walk u v)
            (a b : V₂) (ha : u = Sum.inr a) (hb : v = Sum.inr b)
            (r : G₂.toSimpleGraph.Walk a b),
            w.support = r.support.map Sum.inr → w.edges = r.edges.map (Sym2.map Sum.inr) := by
          intro u v w; induction w with
          | nil =>
            intro a b ha hb r hs
            cases r with
            | nil => rfl
            | cons _ _ => simp [SimpleGraph.Walk.support] at hs
          | @cons u1 u2 u3 h12 w' ihw =>
            intro a b ha hb r hs
            cases r with
            | nil => simp [SimpleGraph.Walk.support] at hs
            | @cons a1 a2 a3 hr12 r' =>
              simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at hs
              have h2 : u2 = Sum.inr a2 := by
                have hhead := congrArg List.head? hs.2
                cases w' <;> cases r' <;> simp at hhead <;> exact hhead
              simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.cons.injEq]
              exact ⟨by rw [ha, h2]; rfl, ihw a2 b h2 hb r' hs.2⟩
        exact hmap p y' y' rfl rfl q hsupp
      rw [hEq] at h1
      exact h1.of_map _
    exact h₂ q hq_cyc

theorem ColorGraph.sum_regular [Fintype I] {G₁ : ColorGraph V₁ I} {G₂ : ColorGraph V₂ I}
    {d : ℕ} (h₁ : G₁.Regular d) (h₂ : G₂.Regular d) : (G₁.sum G₂).Regular d := by
  rintro (x | y)
  · convert h₁ x using 2; ext i; simp [ColorGraph.sum]
  · convert h₂ y using 2; ext i; simp [ColorGraph.sum]

private theorem locallyConstant_sumElim {α : Type*} {f₁ : V₁ → α} {f₂ : V₂ → α}
    (h₁ : IsLocallyConstant f₁) (h₂ : IsLocallyConstant f₂) :
    IsLocallyConstant (Sum.elim f₁ f₂) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro (x | y)
  · obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (h₁.eventually_eq x)
    refine Filter.mem_of_superset ((IsOpenEmbedding.inl.isOpenMap U hUopen).mem_nhds ⟨x, hxU, rfl⟩) ?_
    rintro _ ⟨x', hx', rfl⟩; exact hUsub hx'
  · obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp (h₂.eventually_eq y)
    refine Filter.mem_of_superset ((IsOpenEmbedding.inr.isOpenMap U hUopen).mem_nhds ⟨y, hyU, rfl⟩) ?_
    rintro _ ⟨y', hy', rfl⟩; exact hUsub hy'

private theorem isBorelMap_sumElim [MeasurableSpace V₁] [BorelSpace V₁]
    [MeasurableSpace V₂] [BorelSpace V₂] [MeasurableSpace (V₁ ⊕ V₂)] [BorelSpace (V₁ ⊕ V₂)]
    {α : Type*} {f₁ : V₁ → α} {f₂ : V₂ → α}
    (h₁ : IsBorelMap f₁) (h₂ : IsBorelMap f₂) :
    IsBorelMap (Sum.elim f₁ f₂) := by
  intro a
  have hEq : Sum.elim f₁ f₂ ⁻¹' {a} = Sum.inl '' (f₁ ⁻¹' {a}) ∪ Sum.inr '' (f₂ ⁻¹' {a}) := by
    ext (x | y) <;> simp
  rw [hEq]
  exact (IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr (h₁ a)).union
    (IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr (h₂ a))

private theorem baireOne_sumElim {α : Type*} {f₁ : V₁ → α} {f₂ : V₂ → α}
    (h₁ : BaireOne f₁) (h₂ : BaireOne f₂) : BaireOne (Sum.elim f₁ f₂) := by
  obtain ⟨a₁, ha₁, hl₁⟩ := h₁
  obtain ⟨a₂, ha₂, hl₂⟩ := h₂
  refine ⟨fun n => Sum.elim (a₁ n) (a₂ n), fun n => locallyConstant_sumElim (ha₁ n) (ha₂ n), ?_⟩
  rintro (x | y)
  · exact hl₁ x
  · exact hl₂ y

private theorem sum_isMatching_iff (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) {k : ℕ}
    (inst₁ : ColorGraph.Inst V₁ I k) (inst₂ : ColorGraph.Inst V₂ I k) :
    (G₁.sum G₂).IsMatching k (Sum.elim inst₁ inst₂) ↔
      G₁.IsMatching k inst₁ ∧ G₂.IsMatching k inst₂ := by
  constructor
  · intro h
    refine ⟨fun x c i r hi => ?_, fun y c i r hi => ?_⟩
    · have := h (Sum.inl x) c i r hi
      exact ⟨(G₁.sum_active_inl G₂ i x).mp this.1, this.2⟩
    · have := h (Sum.inr y) c i r hi
      exact ⟨(G₁.sum_active_inr G₂ i y).mp this.1, this.2⟩
  · rintro ⟨h1, h2⟩ (x | y) c i r hi
    · have := h1 x c i r hi
      exact ⟨(G₁.sum_active_inl G₂ i x).mpr this.1, this.2⟩
    · have := h2 y c i r hi
      exact ⟨(G₁.sum_active_inr G₂ i y).mpr this.1, this.2⟩

private theorem sum_coversSide_iff (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) {s : Bool} {k : ℕ}
    (inst₁ : ColorGraph.Inst V₁ I k) (inst₂ : ColorGraph.Inst V₂ I k) :
    (G₁.sum G₂).CoversSide s k (Sum.elim inst₁ inst₂) ↔
      G₁.CoversSide s k inst₁ ∧ G₂.CoversSide s k inst₂ := by
  constructor
  · intro ⟨hm, hc⟩
    have ⟨hm1, hm2⟩ := (sum_isMatching_iff G₁ G₂ inst₁ inst₂).mp hm
    exact ⟨⟨hm1, fun x hx c => hc (Sum.inl x) hx c⟩, ⟨hm2, fun y hy c => hc (Sum.inr y) hy c⟩⟩
  · rintro ⟨⟨hm1, hc1⟩, ⟨hm2, hc2⟩⟩
    refine ⟨(sum_isMatching_iff G₁ G₂ inst₁ inst₂).mpr ⟨hm1, hm2⟩, ?_⟩
    rintro (x | y) hs c
    · exact hc1 x hs c
    · exact hc2 y hs c

private theorem sum_isPerfect_iff (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) {k : ℕ}
    (inst₁ : ColorGraph.Inst V₁ I k) (inst₂ : ColorGraph.Inst V₂ I k) :
    (G₁.sum G₂).IsPerfect k (Sum.elim inst₁ inst₂) ↔
      G₁.IsPerfect k inst₁ ∧ G₂.IsPerfect k inst₂ := by
  constructor
  · intro ⟨hm, hc⟩
    have ⟨hm1, hm2⟩ := (sum_isMatching_iff G₁ G₂ inst₁ inst₂).mp hm
    exact ⟨⟨hm1, fun x c => hc (Sum.inl x) c⟩, ⟨hm2, fun y c => hc (Sum.inr y) c⟩⟩
  · rintro ⟨⟨hm1, hc1⟩, ⟨hm2, hc2⟩⟩
    refine ⟨(sum_isMatching_iff G₁ G₂ inst₁ inst₂).mpr ⟨hm1, hm2⟩, ?_⟩
    rintro (x | y) c
    · exact hc1 x c
    · exact hc2 y c

theorem ColorGraph.sum_clopenPerfect (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) :
    (G₁.sum G₂).clopenPerfect = G₁.clopenPerfect ∩ G₂.clopenPerfect := by
  ext k; constructor
  · rintro ⟨inst, hp, hlc⟩
    have hEq : inst = Sum.elim (inst ∘ Sum.inl) (inst ∘ Sum.inr) := by funext u; cases u <;> rfl
    rw [hEq, sum_isPerfect_iff] at hp
    exact ⟨⟨inst ∘ Sum.inl, hp.1, hlc.comp_continuous continuous_inl⟩,
           ⟨inst ∘ Sum.inr, hp.2, hlc.comp_continuous continuous_inr⟩⟩
  · rintro ⟨⟨i₁, hp₁, hlc₁⟩, ⟨i₂, hp₂, hlc₂⟩⟩
    exact ⟨Sum.elim i₁ i₂, (sum_isPerfect_iff G₁ G₂ i₁ i₂).mpr ⟨hp₁, hp₂⟩,
      locallyConstant_sumElim hlc₁ hlc₂⟩

theorem ColorGraph.sum_clopenSide (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) (s : Bool) :
    (G₁.sum G₂).clopenSide s = G₁.clopenSide s ∩ G₂.clopenSide s := by
  ext k; constructor
  · rintro ⟨inst, hc, hlc⟩
    have hEq : inst = Sum.elim (inst ∘ Sum.inl) (inst ∘ Sum.inr) := by funext u; cases u <;> rfl
    rw [hEq, sum_coversSide_iff] at hc
    exact ⟨⟨inst ∘ Sum.inl, hc.1, hlc.comp_continuous continuous_inl⟩,
           ⟨inst ∘ Sum.inr, hc.2, hlc.comp_continuous continuous_inr⟩⟩
  · rintro ⟨⟨i₁, hc₁, hlc₁⟩, ⟨i₂, hc₂, hlc₂⟩⟩
    exact ⟨Sum.elim i₁ i₂, (sum_coversSide_iff G₁ G₂ i₁ i₂).mpr ⟨hc₁, hc₂⟩,
      locallyConstant_sumElim hlc₁ hlc₂⟩

theorem ColorGraph.sum_borelPerfect [MeasurableSpace V₁] [BorelSpace V₁]
    [MeasurableSpace V₂] [BorelSpace V₂] [MeasurableSpace (V₁ ⊕ V₂)] [BorelSpace (V₁ ⊕ V₂)]
    (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) :
    (G₁.sum G₂).borelPerfect = G₁.borelPerfect ∩ G₂.borelPerfect := by
  ext k; constructor
  · rintro ⟨inst, hp, hb⟩
    have hEq : inst = Sum.elim (inst ∘ Sum.inl) (inst ∘ Sum.inr) := by funext u; cases u <;> rfl
    rw [hEq, sum_isPerfect_iff] at hp
    exact ⟨⟨inst ∘ Sum.inl, hp.1, fun a => continuous_inl.measurable (hb a)⟩,
           ⟨inst ∘ Sum.inr, hp.2, fun a => continuous_inr.measurable (hb a)⟩⟩
  · rintro ⟨⟨i₁, hp₁, hb₁⟩, ⟨i₂, hp₂, hb₂⟩⟩
    exact ⟨Sum.elim i₁ i₂, (sum_isPerfect_iff G₁ G₂ i₁ i₂).mpr ⟨hp₁, hp₂⟩,
      isBorelMap_sumElim hb₁ hb₂⟩

theorem ColorGraph.sum_borelSide [MeasurableSpace V₁] [BorelSpace V₁]
    [MeasurableSpace V₂] [BorelSpace V₂] [MeasurableSpace (V₁ ⊕ V₂)] [BorelSpace (V₁ ⊕ V₂)]
    (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) (s : Bool) :
    (G₁.sum G₂).borelSide s = G₁.borelSide s ∩ G₂.borelSide s := by
  ext k; constructor
  · rintro ⟨inst, hc, hb⟩
    have hEq : inst = Sum.elim (inst ∘ Sum.inl) (inst ∘ Sum.inr) := by funext u; cases u <;> rfl
    rw [hEq, sum_coversSide_iff] at hc
    exact ⟨⟨inst ∘ Sum.inl, hc.1, fun a => continuous_inl.measurable (hb a)⟩,
           ⟨inst ∘ Sum.inr, hc.2, fun a => continuous_inr.measurable (hb a)⟩⟩
  · rintro ⟨⟨i₁, hc₁, hb₁⟩, ⟨i₂, hc₂, hb₂⟩⟩
    exact ⟨Sum.elim i₁ i₂, (sum_coversSide_iff G₁ G₂ i₁ i₂).mpr ⟨hc₁, hc₂⟩,
      isBorelMap_sumElim hb₁ hb₂⟩

theorem ColorGraph.sum_bairePerfect (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) :
    (G₁.sum G₂).bairePerfect = G₁.bairePerfect ∩ G₂.bairePerfect := by
  ext k; constructor
  · rintro ⟨inst, hp, ⟨a, ha, hl⟩⟩
    have hEq : inst = Sum.elim (inst ∘ Sum.inl) (inst ∘ Sum.inr) := by funext u; cases u <;> rfl
    rw [hEq, sum_isPerfect_iff] at hp
    exact ⟨⟨inst ∘ Sum.inl, hp.1, fun n => a n ∘ Sum.inl, fun n => (ha n).comp_continuous continuous_inl, fun x => hl (Sum.inl x)⟩,
           ⟨inst ∘ Sum.inr, hp.2, fun n => a n ∘ Sum.inr, fun n => (ha n).comp_continuous continuous_inr, fun y => hl (Sum.inr y)⟩⟩
  · rintro ⟨⟨i₁, hp₁, hb₁⟩, ⟨i₂, hp₂, hb₂⟩⟩
    exact ⟨Sum.elim i₁ i₂, (sum_isPerfect_iff G₁ G₂ i₁ i₂).mpr ⟨hp₁, hp₂⟩,
      baireOne_sumElim hb₁ hb₂⟩

theorem ColorGraph.sum_baireSide (G₁ : ColorGraph V₁ I) (G₂ : ColorGraph V₂ I) (s : Bool) :
    (G₁.sum G₂).baireSide s = G₁.baireSide s ∩ G₂.baireSide s := by
  ext k; constructor
  · rintro ⟨inst, hc, ⟨a, ha, hl⟩⟩
    have hEq : inst = Sum.elim (inst ∘ Sum.inl) (inst ∘ Sum.inr) := by funext u; cases u <;> rfl
    rw [hEq, sum_coversSide_iff] at hc
    exact ⟨⟨inst ∘ Sum.inl, hc.1, fun n => a n ∘ Sum.inl, fun n => (ha n).comp_continuous continuous_inl, fun x => hl (Sum.inl x)⟩,
           ⟨inst ∘ Sum.inr, hc.2, fun n => a n ∘ Sum.inr, fun n => (ha n).comp_continuous continuous_inr, fun y => hl (Sum.inr y)⟩⟩
  · rintro ⟨⟨i₁, hc₁, hb₁⟩, ⟨i₂, hc₂, hb₂⟩⟩
    exact ⟨Sum.elim i₁ i₂, (sum_coversSide_iff G₁ G₂ i₁ i₂).mpr ⟨hc₁, hc₂⟩,
      baireOne_sumElim hb₁ hb₂⟩

/-- Extend an `InvariantProb` on `G₁` by mass `0` on `G₂` (§9.1). -/
def ColorGraph.InvariantProb.extendLeft {G₁ : ColorGraph V₁ I} (G₂ : ColorGraph V₂ I)
    (ν₁ : G₁.InvariantProb) : (G₁.sum G₂).InvariantProb where
  val U := ν₁.val (Sum.inl ⁻¹' U)
  nonneg U hU := ν₁.nonneg _ (hU.preimage continuous_inl)
  univ_one := by simpa using ν₁.univ_one
  add_disjoint U W hU hW hdj := by
    rw [Set.preimage_union]
    exact ν₁.add_disjoint _ _ (hU.preimage continuous_inl) (hW.preimage continuous_inl)
      (hdj.preimage Sum.inl)
  inv i U hU hsub := by
    have hpre : Sum.inl ⁻¹' ((G₁.sum G₂).turn i '' U) = G₁.turn i '' (Sum.inl ⁻¹' U) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨a | b, ha, hEq⟩
        · exact ⟨a, ha, Sum.inl.inj hEq⟩
        · cases hEq
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Sum.inl a, ha, rfl⟩
    rw [hpre]
    refine ν₁.inv i _ (hU.preimage continuous_inl) fun x hx => ?_
    have h1 := hsub hx
    exact ⟨(G₁.sum_active_inl G₂ i x).mp h1.1, h1.2⟩

/-- Convex combination of `InvariantProb`s on the two summands of `G₁.sum G₂` (§9.2). -/
def ColorGraph.InvariantProb.sumConvex {G₁ : ColorGraph V₁ I} {G₂ : ColorGraph V₂ I}
    (w₁ w₂ : ℝ) (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hsum : w₁ + w₂ = 1)
    (ν₁ : G₁.InvariantProb) (ν₂ : G₂.InvariantProb) : (G₁.sum G₂).InvariantProb where
  val U := w₁ * ν₁.val (Sum.inl ⁻¹' U) + w₂ * ν₂.val (Sum.inr ⁻¹' U)
  nonneg U hU := add_nonneg (mul_nonneg hw1 (ν₁.nonneg _ (hU.preimage continuous_inl)))
    (mul_nonneg hw2 (ν₂.nonneg _ (hU.preimage continuous_inr)))
  univ_one := by simp [ν₁.univ_one, ν₂.univ_one, hsum]
  add_disjoint U W hU hW hdj := by
    rw [Set.preimage_union, Set.preimage_union,
        ν₁.add_disjoint _ _ (hU.preimage continuous_inl) (hW.preimage continuous_inl) (hdj.preimage Sum.inl),
        ν₂.add_disjoint _ _ (hU.preimage continuous_inr) (hW.preimage continuous_inr) (hdj.preimage Sum.inr)]
    ring
  inv i U hU hsub := by
    have hpre1 : Sum.inl ⁻¹' ((G₁.sum G₂).turn i '' U) = G₁.turn i '' (Sum.inl ⁻¹' U) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨a | b, ha, hEq⟩
        · exact ⟨a, ha, Sum.inl.inj hEq⟩
        · cases hEq
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Sum.inl a, ha, rfl⟩
    have hpre2 : Sum.inr ⁻¹' ((G₁.sum G₂).turn i '' U) = G₂.turn i '' (Sum.inr ⁻¹' U) := by
      ext y; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨a | b, ha, hEq⟩
        · cases hEq
        · exact ⟨b, ha, Sum.inr.inj hEq⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨Sum.inr b, hb, rfl⟩
    rw [hpre1, hpre2,
        ν₁.inv i _ (hU.preimage continuous_inl) (fun x hx => ⟨(G₁.sum_active_inl G₂ i x).mp (hsub hx).1, (hsub hx).2⟩),
        ν₂.inv i _ (hU.preimage continuous_inr) (fun y hy => ⟨(G₁.sum_active_inr G₂ i y).mp (hsub hy).1, (hsub hy).2⟩)]

theorem ColorGraph.HasFullSupportInvariantProb.sum {G₁ : ColorGraph V₁ I} {G₂ : ColorGraph V₂ I}
    (h₁ : G₁.HasFullSupportInvariantProb) (h₂ : G₂.HasFullSupportInvariantProb) :
    (G₁.sum G₂).HasFullSupportInvariantProb := by
  obtain ⟨ν₁, hp₁⟩ := h₁
  obtain ⟨ν₂, hp₂⟩ := h₂
  refine ⟨ColorGraph.InvariantProb.sumConvex (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) ν₁ ν₂,
    fun U hU hne => ?_⟩
  rcases hne with ⟨x | y, hxy⟩
  · have hpos := hp₁ (Sum.inl ⁻¹' U) (hU.preimage continuous_inl) ⟨x, hxy⟩
    have hnn := ν₂.nonneg (Sum.inr ⁻¹' U) (hU.preimage continuous_inr)
    change (1 / 2 : ℝ) * ν₁.val (Sum.inl ⁻¹' U) + (1 / 2 : ℝ) * ν₂.val (Sum.inr ⁻¹' U) > 0
    linarith
  · have hpos := hp₂ (Sum.inr ⁻¹' U) (hU.preimage continuous_inr) ⟨y, hxy⟩
    have hnn := ν₁.nonneg (Sum.inl ⁻¹' U) (hU.preimage continuous_inl)
    change (1 / 2 : ℝ) * ν₁.val (Sum.inl ⁻¹' U) + (1 / 2 : ℝ) * ν₂.val (Sum.inr ⁻¹' U) > 0
    linarith

end DisjointUnion

private theorem summable_pow_half_shift : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1))) := by
  have h : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
  exact h.congr fun n => by ring

private theorem tsum_pow_half_shift : (∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1))) = 1 := by
  have hEq : (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1))) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n; ring
  rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Countable `∑_{n ≥ 0} 2^{-(n+1)} ρ_n` convex combination of `InvariantProb`s (§9.2). -/
def ColorGraph.InvariantProb.tsumPowHalf {V I : Type*} [TopologicalSpace V]
    {G : ColorGraph V I} (ρ : ℕ → G.InvariantProb) : G.InvariantProb where
  val U := ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) * (ρ n).val U
  nonneg U hU := tsum_nonneg fun n => mul_nonneg (by positivity) ((ρ n).nonneg U hU)
  univ_one := by
    simp only [fun n => (ρ n).univ_one, mul_one]
    exact tsum_pow_half_shift
  add_disjoint U W hU hW hdj := by
    have hsumU : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) * (ρ n).val U) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) ((ρ n).nonneg U hU))
        (fun n => mul_le_of_le_one_right (by positivity) ((ρ n).val_le_one hU)) summable_pow_half_shift
    have hsumW : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) * (ρ n).val W) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) ((ρ n).nonneg W hW))
        (fun n => mul_le_of_le_one_right (by positivity) ((ρ n).val_le_one hW)) summable_pow_half_shift
    simp only [fun n => (ρ n).add_disjoint U W hU hW hdj, mul_add]
    exact hsumU.tsum_add hsumW
  inv i U hU hsub := by
    congr 1; funext n; rw [(ρ n).inv i U hU hsub]

theorem ColorGraph.InvariantProb.tsumPowHalf_pos {V I : Type*} [TopologicalSpace V]
    {G : ColorGraph V I} (ρ : ℕ → G.InvariantProb) {U : Set V} (hU : IsClopen U)
    {n : ℕ} (hpos : 0 < (ρ n).val U) :
    0 < (ColorGraph.InvariantProb.tsumPowHalf ρ).val U := by
  have hsum : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ (m + 1)) * (ρ m).val U) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) ((ρ m).nonneg U hU))
      (fun m => mul_le_of_le_one_right (by positivity) ((ρ m).val_le_one hU)) summable_pow_half_shift
  have hterm : 0 < ((1 / 2 : ℝ) ^ (n + 1)) * (ρ n).val U := mul_pos (by positivity) hpos
  exact lt_of_lt_of_le hterm (hsum.le_tsum n fun m _ => mul_nonneg (by positivity) ((ρ m).nonneg U hU))


end Paper3
