import Paper1.Section1
import Paper1.TheoremCd

/-!
# Paper 1: Lemma 4.1 as it is stated in the text

`PaperConstants` proves the lemma for signed labels, with the working definition `TutteMargin G W e` of a margin
on the set `W` of remaining vertices. Here the labels are the maps `h i` of Section 1.3, and the margins are
those of Definition 1.1 for the induced graphs `G ↾ W` and `G ↾ (W \ Z)`. Both forms of a margin agree by
`T_induce_iff`.
-/

namespace Paper1

open Topology

/-! ### Margins of induced graphs -/

section Induced

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- An odd component of `G ↾ W` after a cut, as a set of vertices of `G`. -/
theorem IsOddComp.of_induce [DecidableEq V] {S c : Finset W} (h : IsOddComp (G.induce W) Set.univ S c) :
    IsOddComp G W (S.image Subtype.val) (c.image Subtype.val) := by
  have hinj : Function.Injective (Subtype.val : W → V) := Subtype.val_injective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact h.odd
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
    exact y.2
  · intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hx'
    rw [hinj e] at hz
    exact h.disj y hy hz
  · let f : (G.induce W).induce (c : Set W) →g G.induce ((c.image Subtype.val : Finset V) : Set V) :=
      { toFun := fun x => ⟨x.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ x.2)⟩
        map_rel' := fun {x y} hxy => hxy }
    refine h.conn.map f ?_
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨y, hy⟩, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    exact (h.closed x' hx' ⟨y, hy⟩ (Set.mem_univ _) hxy).imp
      (fun h1 => Finset.mem_image_of_mem Subtype.val h1) fun h1 => Finset.mem_image_of_mem Subtype.val h1

/-- An odd component of the graph on `W` after a cut, as a set of vertices of `G ↾ W`. -/
theorem IsOddComp.to_induce [DecidablePred (· ∈ W)] {S c : Finset V} (h : IsOddComp G W S c) :
    IsOddComp (G.induce W) Set.univ (S.subtype (· ∈ W)) (c.subtype (· ∈ W)) := by
  refine ⟨?_, fun _ _ => Set.mem_univ _, ?_, ?_, ?_⟩
  · rw [Finset.card_subtype, Finset.filter_true_of_mem h.sub]
    exact h.odd
  · intro x hx hx'
    exact h.disj x (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hx')
  · obtain ⟨a, ha⟩ := h.nonempty
    refine connected_of_spread ⟨⟨a, h.sub a ha⟩, Finset.mem_subtype.2 ha⟩ ?_
    rintro p ⟨b, hb, hpb⟩ hp x hx
    have h1 := h.induct (p := fun v => ∃ hv : v ∈ W, p ⟨v, hv⟩) (Finset.mem_subtype.1 hb) ⟨b.2, hpb⟩ (by
      rintro y hy z hz hyz ⟨hyW, hpy⟩
      exact ⟨h.sub z hz, hp ⟨y, hyW⟩ (Finset.mem_subtype.2 hy) ⟨z, h.sub z hz⟩ (Finset.mem_subtype.2 hz)
        hyz hpy⟩) x (Finset.mem_subtype.1 hx)
    exact h1.2
  · intro x hx y _ hxy
    exact (h.closed x (Finset.mem_subtype.1 hx) y y.2 hxy).imp Finset.mem_subtype.2 Finset.mem_subtype.2

/-- **The margin of `G` on the set `W` is the margin of the induced graph `G ↾ W`.** -/
theorem tutteMargin_induce_iff {e : ℝ} : TutteMargin (G.induce W) Set.univ e ↔ TutteMargin G W e := by
  classical
  have hinj : Function.Injective (Subtype.val : W → V) := Subtype.val_injective
  constructor
  · intro hT S C hS hC
    have hsub : ∀ c ∈ C, (c.subtype (· ∈ W)).card = c.card := fun c hc => by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (hC c hc).sub]
    have hCinj : Set.InjOn (Finset.subtype (· ∈ W)) (C : Set (Finset V)) := by
      intro c hc d hd e
      ext x
      constructor
      · intro hx
        have h1 : (⟨x, (hC c hc).sub x hx⟩ : W) ∈ d.subtype (· ∈ W) := e ▸ Finset.mem_subtype.2 hx
        exact Finset.mem_subtype.1 h1
      · intro hx
        have h1 : (⟨x, (hC d hd).sub x hx⟩ : W) ∈ c.subtype (· ∈ W) := e ▸ Finset.mem_subtype.2 hx
        exact Finset.mem_subtype.1 h1
    have h := hT (S.subtype (· ∈ W)) (C.image (Finset.subtype (· ∈ W))) (fun _ _ => Set.mem_univ _)
      fun c hc => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        exact (hC d hd).to_induce
    rw [Finset.card_subtype, Finset.filter_true_of_mem hS, Finset.card_image_of_injOn hCinj,
      Finset.sum_image hCinj, Finset.sum_congr rfl fun c hc => by rw [hsub c hc]] at h
    exact h
  · intro hT S C _ hC
    have h := hT (S.image Subtype.val) (C.image (Finset.image Subtype.val))
      (fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
        exact y.2)
      (fun c hc => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        exact (hC d hd).of_induce)
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (Finset.image_injective hinj),
      Finset.sum_image fun _ _ _ _ h => Finset.image_injective hinj h] at h
    simp only [Finset.card_image_of_injective _ hinj] at h
    exact h

/-- The margin on the set `W` is the property `T(e, 1)` of Definition 1.1 for the graph `G ↾ W`. -/
theorem T_induce_iff {e : ℝ} (he : 0 ≤ e) : T (G.induce W) e 1 ↔ TutteMargin G W e :=
  T_iff.trans ((cutoffMargin_one_iff he).trans tutteMargin_induce_iff)

end Induced

/-! ### Lemma 4.1 -/

section Statement

variable {V ι : Type*} [TopologicalSpace V]

/-- **The neighborhood and the margin in Lemma 4.1.** Here `H = G ↾ W` has the margin `e`, and `M = ⌊2/e⌋`. The set
`U` is a clopen neighborhood of `x` in `W`, and `0 < δ ≤ e`. Every clopen `P ⊆ U` lies in a clopen set `Z` within
distance `M` of `P` in `H`. This set has a clopen perfect matching with finitely many labels, and `H - Z` has the
margin `δ`. -/
structure LocalRemoval (h : ι → PartialHomeomorph V V) (W : Set V) (e : ℝ) (x : V) (U : Set V) (δ : ℝ) :
    Prop where
  clopen : IsClopen U
  mem : x ∈ U
  sub : U ⊆ W
  margin_pos : 0 < δ
  margin_le : δ ≤ e
  removal : ∀ P, IsClopen P → P ⊆ U → ∃ Z, IsClopen Z ∧ P ⊆ Z ∧ Z ⊆ ball (labelGraph h) W P ⌊2 / e⌋₊ ∧
    (∃ Q, ClopenMatchingOn h Z Q ∧ {i | (Q i).Nonempty}.Finite) ∧
    T ((labelGraph h).induce (W \ Z)) δ 1

theorem LocalRemoval.of_labels {h : ι → PartialHomeomorph V V}
    {hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x} {hLS : LS h} {W : Set V} {e : ℝ} {x : V} {U : Set V} {δ : ℝ}
    (H : IsLocalRemoval (signed h hne hLS) W e x U ⌊2 / e⌋₊ δ) : LocalRemoval h W e x U δ where
  clopen := H.clopen
  mem := H.mem
  sub := H.sub
  margin_pos := H.margin_pos
  margin_le := H.margin_le
  removal P hP hPU := by
    obtain ⟨Z, h1, h2, h3, ⟨c, hc, hfin⟩, h4⟩ := H.removal P hP hPU
    rw [signed_graph] at h3 h4
    refine ⟨Z, h1, h2, h3, ⟨_, clopenMatchingOn_of_labels h hne hLS hc, ?_⟩, (T_induce_iff H.margin_pos.le).2 h4⟩
    refine (hfin.image Prod.fst).subset ?_
    rintro i ⟨v, hv, hcv⟩
    exact ⟨(i, true), ⟨v, hv, hcv⟩, rfl⟩

/-- **Lemma 4.1 (local removal).** `G` is the graph of labels with (LS) on a Hausdorff space with a clopen base,
`W` is clopen, and `H = G ↾ W` has the Tutte margin `e > 0`. Every `x ∈ W` has a neighborhood and a margin as in
`LocalRemoval`. If at each point of `W` at most `Δ` signed labels lead to a point of `W`, the margin
`(e²/(12Δ(Δ+1)))²` serves for every `x`.
If `H` is bipartite, the margin `e³/(2(2+e)²+e³)` serves for every `x`. -/
theorem lemma41_statement [T2Space V] (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {W : Set V}
    (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : T ((labelGraph h).induce W) e 1) :
    (∀ x ∈ W, ∃ U δ, LocalRemoval h W e x U δ) ∧
    (∀ Δ : ℕ, (∀ v ∈ W, {s | v ∈ signedDom h s ∧ instruction h s v ∈ W}.encard ≤ Δ) →
      ∀ x ∈ W, ∃ U, LocalRemoval h W e x U ((e ^ 2 / (12 * Δ * (Δ + 1))) ^ 2)) ∧
    (((labelGraph h).induce W).IsBipartite →
      ∀ x ∈ W, ∃ U, LocalRemoval h W e x U (e ^ 3 / (2 * (2 + e) ^ 2 + e ^ 3))) := by
  have hgr := signed_graph h hne hLS
  have hb : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U := by
    intro x U hU hx
    obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
    exact ⟨C, hC, hxC, hCU⟩
  have hT' : TutteMargin (signed h hne hLS).graph W e := by
    rw [hgr]
    exact (T_induce_iff he.le).1 hT
  refine ⟨fun x hx => ?_, fun Δ hΔ x hx => ?_, fun hbip x hx => ?_⟩
  · obtain ⟨U, δ, H⟩ := lemma41 (signed h hne hLS) hb hW he hT' hx
    exact ⟨U, δ, .of_labels H⟩
  · obtain ⟨U, H⟩ := lemma41_bounded (signed h hne hLS) hb hW he hT' (Δ := Δ) (fun v hv => by
      have h1 : (signed h hne hLS).signedList W v =
          {s | v ∈ signedDom h s ∧ instruction h s v ∈ W} := by
        ext ⟨i, _ | _⟩ <;> exact Iff.rfl
      rw [h1]
      exact (Set.encard_le_coe_iff_finite_ncard_le.1 (hΔ v hv)).2) hx
    exact ⟨U, .of_labels H⟩
  · obtain ⟨S, hS⟩ := exists_side hbip
    have hmem : ∀ x, ∀ hx : x ∈ W, x ∈ Subtype.val '' S ↔ (⟨x, hx⟩ : W) ∈ S := fun x hx =>
      ⟨fun ⟨y, hy, e⟩ => by subst e; exact hy, fun hy => ⟨_, hy, rfl⟩⟩
    obtain ⟨U, H⟩ := lemma41_bipartite (signed h hne hLS) hb hW he hT' (Sd := Subtype.val '' S)
      (fun x hx y hy hxy => by
        rw [hgr] at hxy
        rw [hmem x hx, hmem y hy]
        exact hS ⟨x, hx⟩ ⟨y, hy⟩ hxy) hx
    exact ⟨U, .of_labels H⟩

end Statement

end Paper1
