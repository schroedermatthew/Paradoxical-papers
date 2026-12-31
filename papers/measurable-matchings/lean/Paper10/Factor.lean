import Paper10.Borel
import Paper10.Choice
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Paper 10: finite graphs and condition (24) (Section 8)

For a finite set `K` of vertices and `S ⊆ K` the graph `G - (Kᶜ ∪ S)` is the graph that `G` induces on `K \ S`. So `oddCount G K S` is
the number `o_K(S)` of the paper, and `Critical G K` is condition (24). Tutte's theorem is taken from Mathlib.
-/

namespace Paper10

open Set Function MeasureTheory
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {A F K S : Set X} {v x y : X}

/-- The number `o_K(S)` of the components of `K - S` with an odd number of vertices. -/
noncomputable def oddCount (G : SimpleGraph X) (K S : Set X) : ℕ := (oddComps G (Kᶜ ∪ S)).ncard

/-- Condition (24): `o_K(S) ≤ |S| - 1` for every nonempty subset `S` of `K`. -/
def Critical (G : SimpleGraph X) (K : Set X) : Prop := ∀ S ⊆ K, S.Nonempty → oddCount G K S + 1 ≤ S.ncard

/-- The odd components of `G - A` are pairwise disjoint nonempty subsets of the complement of `A`. If this complement is finite, there
are finitely many of them. -/
theorem finite_oddComps (hA : Aᶜ.Finite) : (oddComps G A).Finite := by
  refine (hA.finite_subsets).subset ?_
  rintro C ⟨x, hx, rfl, -⟩ y hy
  exact notMem_of_mem_comp hx hy

/-- Components do not change if the vertices outside `A` are given by an injective map. -/
theorem image_reachable {V : Type*} {H : SimpleGraph V} {f : V → X} (hadj : ∀ a b, H.Adj a b ↔ (del G A).Adj (f a) (f b))
    (hr : ∀ x ∉ A, ∃ a, f a = x) (a : V) : f '' {b | H.Reachable a b} = comp G A (f a) := by
  ext x
  constructor
  · rintro ⟨b, ⟨p⟩, rfl⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons e _ ih => exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ((hadj _ _).1 e)) ih
  · rintro ⟨p⟩
    -- walk along `p`
    have h1 : ∀ {u w : X} (p : (del G A).Walk u w) (a : V), f a = u → ∃ b, H.Reachable a b ∧ f b = w := by
      intro u w p
      induction p with
      | nil => exact fun a h => ⟨a, SimpleGraph.Reachable.refl a, h⟩
      | cons e _ ih =>
        rintro a rfl
        obtain ⟨b, hb⟩ := hr _ e.2.2
        obtain ⟨c, h1, h2⟩ := ih b hb
        exact ⟨c, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ((hadj _ _).2 (by rw [hb]; exact e))) h1, h2⟩
    obtain ⟨b, h2, h3⟩ := h1 p a rfl
    exact ⟨b, h2, h3⟩

/-- **Tutte's theorem** for the graph that `G` induces on a finite set `F`. -/
theorem tutte_set (hF : F.Finite) (h : ∀ S ⊆ F, (oddComps G (Fᶜ ∪ S)).ncard ≤ S.ncard) :
    ∃ m : X → X, IsMatching G m ∧ (∀ x ∈ F, m x ∈ F ∧ m x ≠ x) ∧ ∀ x ∉ F, m x = x := by
  classical
  have : Finite F := hF
  obtain ⟨M, hM⟩ := (SimpleGraph.tutte (G := G.induce F)).2 (by
    intro u hu
    set S : Set X := Subtype.val '' u with hS
    have hSF : S ⊆ F := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have h1 := h S hSF
    rw [hS, ncard_image_of_injective _ Subtype.val_injective] at h1
    refine absurd (lt_of_lt_of_le hu ?_) (not_lt.2 h1)
    -- the components of the graph in Mathlib's statement
    let V := ((⊤ : (G.induce F).Subgraph).deleteVerts u).verts
    let H := ((⊤ : (G.induce F).Subgraph).deleteVerts u).coe
    let f : V → X := fun a => (a : F)
    have hf : Injective f := fun a b hab => Subtype.ext (Subtype.ext hab)
    have hadj : ∀ a b : V, H.Adj a b ↔ (del G (Fᶜ ∪ Subtype.val '' u)).Adj (f a) (f b) := by
      intro a b
      have ha : (a : F) ∉ u := a.2.2
      have hb : (b : F) ∉ u := b.2.2
      have ha' : f a ∉ Fᶜ ∪ Subtype.val '' u := by
        rintro (h2 | ⟨x, hx, h2⟩)
        · exact h2 (a : F).2
        · exact ha (Subtype.ext h2 ▸ hx)
      have hb' : f b ∉ Fᶜ ∪ Subtype.val '' u := by
        rintro (h2 | ⟨x, hx, h2⟩)
        · exact h2 (b : F).2
        · exact hb (Subtype.ext h2 ▸ hx)
      constructor
      · intro e
        have h2 := (SimpleGraph.Subgraph.deleteVerts_adj.1 e).2.2.2.2
        exact ⟨h2, ha', hb'⟩
      · intro e
        exact SimpleGraph.Subgraph.deleteVerts_adj.2 ⟨mem_univ _, ha, mem_univ _, hb, e.1⟩
    have hr : ∀ x ∉ Fᶜ ∪ Subtype.val '' u, ∃ a, f a = x := by
      intro x hx
      have hxF : x ∈ F := by_contra fun h2 => hx (.inl h2)
      exact ⟨⟨⟨x, hxF⟩, mem_univ _, fun h2 => hx (.inr ⟨_, h2, rfl⟩)⟩, rfl⟩
    refine ncard_le_ncard_of_injOn (fun c : H.ConnectedComponent => f '' c.supp) ?_ ?_ (finite_oddComps ?_)
    · intro c hc
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ a =>
        have h2 : f '' (H.connectedComponentMk a).supp = comp G (Fᶜ ∪ Subtype.val '' u) (f a) := by
          rw [← image_reachable hadj hr a]
          congr 1
          ext b
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        have h3 : (f '' (H.connectedComponentMk a).supp).ncard = (H.connectedComponentMk a).supp.ncard := ncard_image_of_injective _ hf
        refine ⟨f a, ?_, h2, ?_, ?_⟩
        · intro h4
          rcases h4 with h4 | ⟨x, hx, h4⟩
          · exact h4 (a : F).2
          · exact a.2.2 (Subtype.ext h4 ▸ hx)
        · exact (toFinite _).image f
        · rw [h3]; exact hc
    · intro c _ c' _ hcc
      exact SimpleGraph.ConnectedComponent.supp_injective (hf.image_injective hcc)
    · exact hF.subset fun x hx => by_contra fun h2 => hx (.inl h2))
  -- the partner map
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose w hw hw' using hM
  have hinv : ∀ a : F, w (w a) = a := fun a => (hw' (w a) a (hw a).symm).symm
  refine ⟨fun x => if hx : x ∈ F then w ⟨x, hx⟩ else x, ⟨fun x => ?_, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => dite_eq_right hx⟩
  · by_cases hx : x ∈ F
    · simp only [hx, dite_true, Subtype.coe_prop, Subtype.coe_eta, hinv]
    · simp only [hx, dite_false]
  · by_cases hxF : x ∈ F
    · simp only [hxF, dite_true]
      exact (hw ⟨x, hxF⟩).adj_sub
    · exact absurd (dite_eq_right hxF) hx
  · simp only [hx, dite_true]
    exact ⟨(w ⟨x, hx⟩).2, fun h1 => (hw ⟨x, hx⟩).adj_sub.ne' (Subtype.ext h1)⟩

/-- If `K` satisfies (24), then `K - v` has a perfect matching for every vertex `v` of `K`. -/
theorem Critical.exists_matching (hK : K.Finite) (h : Critical G K) (hv : v ∈ K) :
    ∃ m : X → X, IsMatching G m ∧ (∀ x ∈ K \ {v}, m x ∈ K \ {v} ∧ m x ≠ x) ∧ ∀ x ∉ K \ {v}, m x = x := by
  refine tutte_set (hK.subset sdiff_subset) fun S hS => ?_
  have h1 := h (insert v S) (insert_subset hv (hS.trans sdiff_subset)) (insert_nonempty v S)
  have hvS : v ∉ S := fun hv' => (hS hv').2 rfl
  rw [ncard_insert_of_notMem hvS (hK.subset (hS.trans sdiff_subset))] at h1
  have h2 : (K \ {v})ᶜ ∪ S = Kᶜ ∪ insert v S := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_sdiff, mem_singleton_iff, mem_insert_iff, not_and, not_not]
    tauto
  rw [h2]
  exact Nat.le_of_succ_le_succ h1

section Measurable

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {𝒦 : Set (Set X)} {φ : X → ℝ} {V : Set X}

/-- **Perfect matchings on a Borel family.** If all members `K` satisfy (24) and the Borel set `V` contains exactly one point of every
member, then there is a Borel matching that covers all points of the members outside `V`, inside the members. -/
theorem MPRel.IsFam.exists_matching (h : R.IsFam 𝒦) (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ)
    (hV : MeasurableSet V) (hV1 : ∀ K ∈ 𝒦, ∃! v, v ∈ K ∧ v ∈ V) (hcrit : ∀ K ∈ 𝒦, Critical G K) :
    ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ (∀ K ∈ 𝒦, ∀ x ∈ K \ V, m x ∈ K \ V ∧ m x ≠ x) ∧
      ∀ x, x ∉ ⋃₀ 𝒦 \ V → m x = x := by
  classical
  let Q : Set X → (X → ℕ) → Prop := fun K c => ∀ y ∈ K \ V, R.tot (c y) y ∈ K \ V ∧
    R.tot (c (R.tot (c y) y)) (R.tot (c y) y) = y ∧ G.Adj y (R.tot (c y) y)
  obtain ⟨c, hc, hQ⟩ : ∃ c, Measurable c ∧ ∀ K ∈ 𝒦, Q K c := by
    refine h.exists_choice hφ hφm (Q := Q) ?_ ?_ ?_
    · intro K _ c c' hcc h1 y hy
      obtain ⟨h2, h3, h4⟩ := h1 y hy
      rw [← hcc y hy.1, ← hcc _ h2.1]
      exact ⟨h2, h3, h4⟩
    · intro c hc
      have hf : Measurable fun y => R.tot (c y) y := by
        refine measurable_from_prod_countable_right (f := fun q : ℕ × X => R.tot q.1 q.2) (fun n => R.measurable_tot n) |>.comp
          (hc.prodMk measurable_id)
      have h1 : {x | ∃ K ∈ 𝒦, x ∈ K ∧ Q K c} = {x | x ∈ ⋃₀ 𝒦 ∧ ∀ y, R.r x y → ((∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) → y ∉ V →
          ((∃ K ∈ 𝒦, x ∈ K ∧ R.tot (c y) y ∈ K) ∧ R.tot (c y) y ∉ V) ∧
            R.tot (c (R.tot (c y) y)) (R.tot (c y) y) = y ∧ G.Adj y (R.tot (c y) y))} := by
        ext x
        constructor
        · rintro ⟨K, hK, hx, h2⟩
          refine ⟨⟨K, hK, hx⟩, fun y _ ⟨L, hL, hxL, hyL⟩ hyV => ?_⟩
          obtain rfl := h.eq_of_mem hK hL hx hxL
          obtain ⟨h3, h4, h5⟩ := h2 y ⟨hyL, hyV⟩
          exact ⟨⟨⟨K, hK, hx, h3.1⟩, h3.2⟩, h4, h5⟩
        · rintro ⟨⟨K, hK, hx⟩, h2⟩
          refine ⟨K, hK, hx, fun y hy => ?_⟩
          obtain ⟨⟨⟨L, hL, hxL, h3⟩, h4⟩, h5, h6⟩ := h2 y (h.rel K hK x hx y hy.1) ⟨K, hK, hx, hy.1⟩ hy.2
          obtain rfl := h.eq_of_mem hK hL hx hxL
          exact ⟨⟨h3, h4⟩, h5, h6⟩
      rw [h1]
      refine (h.measurableSet_sUnion.mem.and (R.measurable_forall (Q := fun x y => (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) → y ∉ V →
          ((∃ K ∈ 𝒦, x ∈ K ∧ R.tot (c y) y ∈ K) ∧ R.tot (c y) y ∉ V) ∧
            R.tot (c (R.tot (c y) y)) (R.tot (c y) y) = y ∧ G.Adj y (R.tot (c y) y)) measurable_id ?_)).setOf
      have hf2 : Measurable fun q : X × X => R.tot (c q.2) q.2 := hf.comp measurable_snd
      refine h.measurable.imp ((hV.mem.comp measurable_snd).not.imp (Measurable.and (Measurable.and ?_ ?_) (Measurable.and ?_ ?_)))
      · exact h.measurable.comp (measurable_fst.prodMk hf2)
      · exact (hV.mem.comp hf2).not
      · exact (hf.comp hf2).eq measurable_snd
      · exact hG.measurable.comp (measurable_snd.prodMk hf2)
    · intro K hK
      obtain ⟨v, ⟨hvK, hvV⟩, hv⟩ := hV1 K hK
      obtain ⟨m, h1, h2, -⟩ := (hcrit K hK).exists_matching (h.finite K hK) hvK
      have hKV : K \ V = K \ {v} := by
        ext x
        exact ⟨fun hx => ⟨hx.1, fun h3 => hx.2 (by rw [mem_singleton_iff.1 h3]; exact hvV)⟩, fun hx => ⟨hx.1, fun h3 => hx.2 (hv x ⟨hx.1, h3⟩)⟩⟩
      choose c hc using fun x => R.rel_iff.1 (h1.rel hG x)
      refine ⟨c, fun y hy => ?_⟩
      rw [(hc y).2, (hc (m y)).2, hKV]
      rw [hKV] at hy
      exact ⟨(h2 y hy).1, h1.invol y, h1.adj y (h2 y hy).2⟩
  have hf : Measurable fun y => R.tot (c y) y :=
    measurable_from_prod_countable_right (f := fun q : ℕ × X => R.tot q.1 q.2) (fun n => R.measurable_tot n) |>.comp
      (hc.prodMk measurable_id)
  have hD : MeasurableSet (⋃₀ 𝒦 \ V) := h.measurableSet_sUnion.diff hV
  have hin : ∀ x ∈ ⋃₀ 𝒦 \ V, (if x ∈ ⋃₀ 𝒦 \ V then R.tot (c x) x else x) = R.tot (c x) x := fun x hx => ite_eq_left hx
  have hout : ∀ x ∉ ⋃₀ 𝒦 \ V, (if x ∈ ⋃₀ 𝒦 \ V then R.tot (c x) x else x) = x := fun x hx => ite_eq_right hx
  refine ⟨fun x => if x ∈ ⋃₀ 𝒦 \ V then R.tot (c x) x else x, ⟨fun x => ?_, fun x hx => ?_⟩, Measurable.ite hD hf measurable_id,
    fun K hK x hx => ?_, hout⟩
  · by_cases hxD : x ∈ ⋃₀ 𝒦 \ V
    · obtain ⟨⟨K, hK, hxK⟩, hxV⟩ := hxD
      obtain ⟨h1, h2, -⟩ := hQ K hK x ⟨hxK, hxV⟩
      rw [hin x ⟨⟨K, hK, hxK⟩, hxV⟩, hin _ ⟨⟨K, hK, h1.1⟩, h1.2⟩, h2]
    · rw [hout x hxD, hout x hxD]
  · by_cases hxD : x ∈ ⋃₀ 𝒦 \ V
    · obtain ⟨⟨K, hK, hxK⟩, hxV⟩ := hxD
      rw [hin x ⟨⟨K, hK, hxK⟩, hxV⟩]
      exact (hQ K hK x ⟨hxK, hxV⟩).2.2
    · exact absurd (hout x hxD) hx
  · obtain ⟨h1, -, h3⟩ := hQ K hK x hx
    beta_reduce
    rw [hin x ⟨⟨K, hK, hx.1⟩, hx.2⟩]
    exact ⟨h1, h3.ne'⟩

end Measurable

end Paper10
