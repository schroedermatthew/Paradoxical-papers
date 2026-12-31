import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Perfect
import Paper2.Growth
import Paper2.Separation

/-!
# Paper 2, §9. The diagonal test and disjoint union in Corollary 5

The same ordered lists occur on both sides. Lemma A.3 gives the
equation for each list. Comparing two colors then gives the finite
test of §3. In the disjoint sum both spectra are intersections,
and an invariant clopen probability can be concentrated on the first summand.
-/

namespace Paper2.Graph

open TopologicalSpace SimpleGraph

variable {V W I : Type*} [TopologicalSpace V] [TopologicalSpace W]

/-- §9. A Borel perfect load gives a single table with sum k on each allowed list. -/
def DiagonalLists [MeasurableSpace V] {β : Type*} {d : ℕ}
    (G : Graph V (Fin (d+1))) (w : β → ℕ) : Prop :=
  ∀ {k : ℕ} {a : V → Fin (d+1) → ℕ}, G.Perfect a k → Measurable a →
    ∃ v : Fin (d+1) × (β → ℕ) → ℕ, ∀ (C : Fin d → Fin (d+1)) (F : Fin d → β → ℕ),
      Function.Injective C → ∑ i, F i = w → ∑ i, v (C i,F i) = k

/-- Corollary 5, first summand. The coordinates give clopen perfect loads.
The table for a Borel matching reduces to the finite test by comparing colors. -/
theorem diagonal_spectra [MeasurableSpace V] [BorelSpace V] {β : Type*} [Fintype β]
    {d : ℕ} (hd : 3 ≤ d) {G : Graph V (Fin (d + 1))} (gr : G.Regular d)
    {w : β → ℕ} {v : V → Fin (d + 1) → β → ℕ} (hv : G.Valid v)
    (hl : IsLocallyConstant v) (ht : ∀ a, ∑ i, v a i = w)
    (lists : G.DiagonalLists w) :
    G.clopenSpectrum = AddSubmonoid.closure (insert d (Set.range w)) ∧
      G.borelSpectrum = AddSubmonoid.closure (insert d (Set.range w)) := by
  have hc := generators_le_clopenSpectrum gr hv hl ht
  have hb : G.borelSpectrum ≤ AddSubmonoid.closure (insert d (Set.range w)) := by
    rintro k ⟨a, ha, hm⟩
    obtain ⟨u,hs⟩ := lists ha hm
    let f := Function.curry u
    have he : ∀ (C : Fin d → Fin (d+1)) (F : Fin d → β → ℕ),
        Function.Injective C → ∑ i, F i = w → ∑ i, f (C i) (F i) = k := hs
    apply (rowEquations_iff hd).mp
    refine ⟨f (Fin.last d), fun F hF => ?_⟩
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (he Fin.castSucc F (Fin.castSucc_injective _) hF)
    exact (color_independent (by omega) he i.castSucc (entry_le_total hF i)).symm
  exact ⟨le_antisymm (G.clopen_le_borel.trans hb) hc,
    le_antisymm hb (hc.trans G.clopen_le_borel)⟩

/-- The union of subsets in the two summands. -/
def sumSet (A : Set V) (B : Set W) : Set (V ⊕ W) :=
  {x | Sum.elim (· ∈ A) (· ∈ B) x}

theorem sumSet_clopen {A : Set V} {B : Set W} (ha : IsClopen A) (hb : IsClopen B) :
    IsClopen (sumSet A B) :=
  ⟨isClosed_sum_iff.mpr ⟨ha.1, hb.1⟩, isOpen_sum_iff.mpr ⟨ha.2, hb.2⟩⟩

/-- The same color acts separately in each summand. -/
def disjointSum (G : Graph V I) (H : Graph W I) : Graph (V ⊕ W) I where
  left := sumSet G.left H.left
  left_clopen := sumSet_clopen G.left_clopen H.left_clopen
  active i := sumSet (G.active i) (H.active i)
  clopen i := sumSet_clopen (G.clopen i) (H.clopen i)
  turn i := (G.turn i).sumCongr (H.turn i)
  invol := by
    rintro i (x | y)
    · exact congrArg Sum.inl (G.invol i x)
    · exact congrArg Sum.inr (H.invol i y)
  stays := by
    rintro i (x | y) h
    · exact G.stays i x h
    · exact H.stays i y h
  changes := by
    rintro i (x | y) h
    · exact G.changes i x h
    · exact H.changes i y h
  unique := by
    rintro (x | y) i j hi hj h
    · exact G.unique x i j hi hj (Sum.inl.inj h)
    · exact H.unique y i j hi hj (Sum.inr.inj h)

variable (G : Graph V I) (H : Graph W I)

theorem disjointSum_graph : (G.disjointSum H).graph = G.graph ⊕g H.graph := by
  ext (x | x) (y | y)
  · constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, Sum.inl.inj h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, congrArg Sum.inl h⟩
  · refine iff_of_false ?_ (not_adj_sum_inl_inr _ _)
    rintro ⟨i, _, h⟩
    exact Sum.inl_ne_inr h
  · refine iff_of_false ?_ (fun h => not_adj_sum_inl_inr _ _ h.symm)
    rintro ⟨i, _, h⟩
    exact Sum.inr_ne_inl h
  · constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, Sum.inr.inj h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, congrArg Sum.inr h⟩

section Loads

variable [Fintype I] {d k : ℕ}

theorem disjointSum_regular (hg : G.Regular d) (hh : H.Regular d) :
    (G.disjointSum H).Regular d := by
  rintro (x | y)
  · exact hg x
  · exact hh y

/-- Pairing constraints restrict to both summands and there is no additional
compatibility condition when the two loads are joined. -/
theorem disjointSum_perfect (w : V ⊕ W → I → ℕ) :
    (G.disjointSum H).Perfect w k ↔
      G.Perfect (w ∘ Sum.inl) k ∧ H.Perfect (w ∘ Sum.inr) k := by
  constructor
  · intro h
    exact ⟨⟨⟨fun x => h.off (.inl x), fun x => h.symm (.inl x)⟩, fun x => h.total (.inl x)⟩,
      ⟨⟨fun y => h.off (.inr y), fun y => h.symm (.inr y)⟩, fun y => h.total (.inr y)⟩⟩
  · rintro ⟨hg, hh⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (x | y)
      · exact hg.off x
      · exact hh.off y
    · rintro (x | y)
      · exact hg.symm x
      · exact hh.symm y
    · rintro (x | y)
      · exact hg.total x
      · exact hh.total y

theorem disjointSum_clopenSpectrum :
    (G.disjointSum H).clopenSpectrum = G.clopenSpectrum ⊓ H.clopenSpectrum := by
  ext k
  constructor
  · rintro ⟨w, hw, hl⟩
    obtain ⟨hg, hh⟩ := (G.disjointSum_perfect H w).mp hw
    exact ⟨⟨_, hg, hl.comp_continuous continuous_inl⟩, ⟨_, hh, hl.comp_continuous continuous_inr⟩⟩
  · rintro ⟨⟨u, hu, lu⟩, ⟨v, hv, lv⟩⟩
    exact ⟨Sum.elim u v, (G.disjointSum_perfect H _).mpr ⟨hu, hv⟩,
      fun A => isOpen_sum_iff.mpr ⟨lu A, lv A⟩⟩

variable [MeasurableSpace V] [MeasurableSpace W]

theorem disjointSum_borelSpectrum :
    (G.disjointSum H).borelSpectrum = G.borelSpectrum ⊓ H.borelSpectrum := by
  ext k
  constructor
  · rintro ⟨w, hw, hm⟩
    obtain ⟨hg, hh⟩ := (G.disjointSum_perfect H w).mp hw
    exact ⟨⟨_, hg, hm.comp measurable_inl⟩, ⟨_, hh, hm.comp measurable_inr⟩⟩
  · rintro ⟨⟨u, hu, mu⟩, ⟨v, hv, mv⟩⟩
    exact ⟨Sum.elim u v, (G.disjointSum_perfect H _).mpr ⟨hu, hv⟩, mu.sumElim mv⟩

end Loads

/-- A clopen color restriction in the sum restricts to a clopen color restriction
of the first graph, including the case of an empty intersection. -/
theorem disjointSum_pair_inl (r : Set (V ⊕ W) × Set (V ⊕ W))
    (hr : r ∈ (G.disjointSum H).pairs) :
    (Sum.inl ⁻¹' r.1, Sum.inl ⁻¹' r.2) ∈ G.pairs := by
  obtain ⟨i, hc, hs, he⟩ := hr
  refine ⟨i, hc.preimage continuous_inl, fun x hx => hs hx, ?_⟩
  change Sum.inl ⁻¹' r.2 = G.turn i '' (Sum.inl ⁻¹' r.1)
  rw [he]
  ext x
  constructor
  · rintro ⟨y | y, hy, h⟩
    · exact ⟨y, hy, Sum.inl.inj h⟩
    · exact (Sum.inr_ne_inl h).elim
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Sum.inl y, hy, rfl⟩

/-- Give the second summand mass zero. -/
theorem disjointSum_invariant (hg : HasInvariantProb G.pairs) :
    HasInvariantProb (G.disjointSum H).pairs := by
  obtain ⟨μ, hμ, hi⟩ := hg
  refine ⟨fun A => μ (Sum.inl ⁻¹' A), ⟨?_, hμ.univ, ?_⟩,
    fun r hr => hi _ (G.disjointSum_pair_inl H r hr)⟩
  · exact fun A hA => hμ.nonneg _ (hA.preimage continuous_inl)
  · intro A hA B hB h
    exact hμ.add _ (hA.preimage continuous_inl) _ (hB.preimage continuous_inl)
      (Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp h hx hy)

private theorem acyclic_range {X Y : Type*} {A : SimpleGraph X} {B : SimpleGraph Y}
    (f : X → Y) (hf : Function.Injective f) (href : ∀ x y, B.Adj (f x) (f y) → A.Adj x y)
    (ha : A.IsAcyclic) : (B.induce (Set.range f)).IsAcyclic := by
  let e := Equiv.ofInjective f hf
  let h : B.induce (Set.range f) →g A :=
    { toFun := e.symm
      map_rel' := by
        intro x y hxy
        obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨y, rfl⟩ := e.surjective y
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact href x y hxy }
  exact ha.comap h e.symm.injective

/-- A cycle would be supported in one of the two summands. -/
theorem disjointSum_acyclic (hg : G.graph.IsAcyclic) (hh : H.graph.IsAcyclic) :
    (G.disjointSum H).graph.IsAcyclic := by
  rw [disjointSum_graph]
  rintro (v | w) p hp
  · let s := Set.range (@Sum.inl V W)
    have h : ∀ x ∈ p.support, x ∈ s := by
      rintro (x | y) hy
      · exact ⟨x, rfl⟩
      · exact (not_reachable_sum_inl_inr v y
          (Walk.reachable_of_mem_support p.start_mem_support hy)).elim
    have ha : ((G.graph ⊕g H.graph).induce s).IsAcyclic :=
      acyclic_range _ Sum.inl_injective (fun _ _ h => h) hg
    apply ha (p.induce s h)
    apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    simpa using hp
  · let s := Set.range (@Sum.inr V W)
    have h : ∀ x ∈ p.support, x ∈ s := by
      rintro (x | y) hx
      · exact (not_reachable_sum_inl_inr x w
          (Walk.reachable_of_mem_support hx p.start_mem_support)).elim
      · exact ⟨y, rfl⟩
    have ha : ((G.graph ⊕g H.graph).induce s).IsAcyclic :=
      acyclic_range _ Sum.inr_injective (fun _ _ h => h) hh
    apply ha (p.induce s h)
    apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    simpa using hp

/-- Every neighborhood in the sum contains a second point of the same summand. -/
theorem sum_perfectSpace [PerfectSpace V] [PerfectSpace W] : PerfectSpace (V ⊕ W) := by
  constructor
  rintro (x | y) _
  · apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨z, ⟨hz, _⟩, hzx⟩ := accPt_iff_nhds.mp
      (PerfectSpace.univ_preperfect x (Set.mem_univ _)) (Sum.inl ⁻¹' U)
        (continuous_inl.continuousAt hU)
    exact ⟨Sum.inl z, ⟨hz, Set.mem_univ _⟩, fun h => hzx (Sum.inl.inj h)⟩
  · apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨z, ⟨hz, _⟩, hzy⟩ := accPt_iff_nhds.mp
      (PerfectSpace.univ_preperfect y (Set.mem_univ _)) (Sum.inr ⁻¹' U)
        (continuous_inr.continuousAt hU)
    exact ⟨Sum.inr z, ⟨hz, Set.mem_univ _⟩, fun h => hzy (Sum.inr.inj h)⟩

/-- All five Cantor space conditions in §1.1 are preserved. -/
theorem sum_cantor [Nonempty V] [CompactSpace V] [MetrizableSpace V]
    [ZeroDimensionalSpace V] [PerfectSpace V] [Nonempty W] [CompactSpace W]
    [MetrizableSpace W] [ZeroDimensionalSpace W] [PerfectSpace W] :
    Nonempty (V ⊕ W) ∧ CompactSpace (V ⊕ W) ∧ MetrizableSpace (V ⊕ W) ∧
      ZeroDimensionalSpace (V ⊕ W) ∧ PerfectSpace (V ⊕ W) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, sum_perfectSpace⟩

variable [MeasurableSpace V] [MeasurableSpace W]

/-- The measurable structure used for joining two Borel loads agrees with the
Borel structure of the topological sum. -/
theorem sum_borelSpace [BorelSpace V] [BorelSpace W] : BorelSpace (V ⊕ W) := by
  constructor
  apply le_antisymm
  · intro U hU
    obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hU
    let : MeasurableSpace (V ⊕ W) := borel _
    have : BorelSpace (V ⊕ W) := ⟨rfl⟩
    have hleft : MeasurableSet ((@Sum.inl V W) '' (Sum.inl ⁻¹' U)) :=
      Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image' hl
    have hright : MeasurableSet ((@Sum.inr V W) '' (Sum.inr ⁻¹' U)) :=
      Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image' hr
    have he : (@Sum.inl V W) '' (Sum.inl ⁻¹' U) ∪ (@Sum.inr V W) '' (Sum.inr ⁻¹' U) = U := by
      ext (x | y) <;> simp
    rw [← he]
    exact hleft.union hright
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    obtain ⟨hl, hr⟩ := isOpen_sum_iff.mp hU
    exact measurableSet_sum_iff.mpr ⟨hl.measurableSet, hr.measurableSet⟩

/-- Corollary 5, final paragraph. Given the diagonal forest and the forest
with full Borel spectrum, the construction uses their common palette. -/
theorem corollary5_sum [Fintype I] {d : ℕ} {M S : AddSubmonoid ℕ} (hMS : M ≤ S)
    (gr : G.Regular d) (ga : G.graph.IsAcyclic) (gp : HasInvariantProb G.pairs)
    (gc : G.clopenSpectrum = S) (gb : G.borelSpectrum = S)
    (hr : H.Regular d) (ha : H.graph.IsAcyclic)
    (hc : H.clopenSpectrum = M) (hb : H.borelSpectrum = ⊤) :
    (G.disjointSum H).Regular d ∧ (G.disjointSum H).graph.IsAcyclic ∧
    HasInvariantProb (G.disjointSum H).pairs ∧
    (G.disjointSum H).clopenSpectrum = M ∧ (G.disjointSum H).borelSpectrum = S := by
  refine ⟨G.disjointSum_regular H gr hr, G.disjointSum_acyclic H ga ha,
    G.disjointSum_invariant H gp, ?_, ?_⟩
  · rw [disjointSum_clopenSpectrum, gc, hc, inf_eq_right.mpr hMS]
  · rw [disjointSum_borelSpectrum, gb, hb, inf_top_eq]

end Paper2.Graph
