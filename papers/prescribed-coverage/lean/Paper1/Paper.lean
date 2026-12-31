import Paper1.TheoremO
import Mathlib.Topology.PartialHomeomorph.Defs

/-!
# Paper 1: Theorem O, Lemma 3.1 and Theorem A in the paper's own terms

The maps `h i` are Mathlib's `PartialHomeomorph V V`: homeomorphisms from a subspace
`(h i).source` onto a subspace `(h i).target`, with no assumption that either is open.
-/

namespace Paper1

open Topology

section Statements

variable {V ι : Type*} [TopologicalSpace V]

/-- Where a signed label is present: `(i, true)` is `i⁺`, present on the domain of `h i`, and
`(i, false)` is `i⁻`, present on its range. -/
def signedDom (h : ι → PartialHomeomorph V V) : ι × Bool → Set V
  | (i, true) => (h i).source
  | (i, false) => (h i).target

/-- **Condition (LS).** Each point has a neighborhood throughout which the same finite list of
signed labels is present. -/
def LS (h : ι → PartialHomeomorph V V) : Prop :=
  ∀ v, {s | v ∈ signedDom h s}.Finite ∧
    ∀ᶠ u in 𝓝 v, {s | u ∈ signedDom h s} = {s | v ∈ signedDom h s}

/-- The graph with the edges `{x, h i x}`, `x` in the domain of `h i`. -/
def labelGraph (h : ι → PartialHomeomorph V V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ i, x ∈ (h i).source ∧ h i x = y

/-- The pieces `P i` and `h i (P i)` of a clopen matching. -/
def piece (h : ι → PartialHomeomorph V V) (P : ι → Set V) : ι × Bool → Set V
  | (i, true) => P i
  | (i, false) => h i '' P i

end Statements

/-- The strict Hall inequality with margin `η`, on the side `A` and on the side `Aᶜ`. -/
def HallMargin {V : Type*} (G : SimpleGraph V) (A : Set V) (η : ℝ) : Prop :=
  ∀ E : Finset V, ((∀ x ∈ E, x ∈ A) ∨ ∀ x ∈ E, x ∉ A) →
    (1 + η) * (E.card : ℝ) ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard

section TheoremO

variable {V ι : Type*} [TopologicalSpace V]

/-- The paper's labels, as signed labels. -/
def signed (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x)
    (hLS : LS h) : Labels V (ι × Bool) where
  inv s := (s.1, !s.2)
  inv_inv := by
    rintro ⟨i, _ | _⟩ <;> rfl
  dom := signedDom h
  act := fun s => match s with
    | (i, true) => h i
    | (i, false) => (h i).symm
  act_mem := by
    rintro ⟨i, _ | _⟩ x hx
    · exact (h i).toPartialEquiv.map_target hx
    · exact (h i).toPartialEquiv.map_source hx
  act_inv := by
    rintro ⟨i, _ | _⟩ x hx
    · exact (h i).toPartialEquiv.right_inv hx
    · exact (h i).toPartialEquiv.left_inv hx
  cont := by
    rintro ⟨i, _ | _⟩
    · exact (h i).continuousOn_invFun
    · exact (h i).continuousOn_toFun
  ne := by
    rintro ⟨i, _ | _⟩ x hx
    · intro e
      have h1 := (h i).toPartialEquiv.map_target hx
      have h2 := (h i).toPartialEquiv.right_inv hx
      exact hne i _ h1 (h2.trans e.symm)
    · exact hne i x hx
  finite := fun x => (hLS x).1
  locConst := fun x => (hLS x).2.mono fun _ hu s => Set.ext_iff.1 hu s

theorem signed_graph (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) :
    (signed h hne hLS).graph = labelGraph h := by
  ext x y
  constructor
  · rintro ⟨⟨i, _ | _⟩, hx, rfl⟩
    · refine ⟨((signed h hne hLS).ne (i, false) x hx).symm, Or.inr ⟨i, ?_, ?_⟩⟩
      · exact (h i).toPartialEquiv.map_target hx
      · exact (h i).toPartialEquiv.right_inv hx
    · exact ⟨((signed h hne hLS).ne (i, true) x hx).symm, Or.inl ⟨i, hx, rfl⟩⟩
  · rintro ⟨_, ⟨i, hx, rfl⟩ | ⟨i, hy, rfl⟩⟩
    · exact ⟨(i, true), hx, rfl⟩
    · exact ⟨(i, false), (h i).toPartialEquiv.map_source hy, (h i).toPartialEquiv.left_inv hy⟩

/-- The pieces of a clopen matching of a clopen set. -/
theorem pieces_of_matching (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {W₀ : Set V} (hW₀ : IsClopen W₀)
    {c : V → ι × Bool} (hc : IsClopenMatching (signed h hne hLS) W₀ c) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      (∀ s, piece h P s ⊆ W₀) ∧ ∀ v ∈ W₀, ∃! s, v ∈ piece h P s := by
  have hcl : ∀ s, IsClopen {v | v ∈ W₀ ∧ c v = s} := by
    intro s
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro v hv
      by_cases hvW : v ∈ W₀
      · filter_upwards [hc.loc v hvW] with u hu
        exact fun h' => hv ⟨hvW, hu.2.symm.trans h'.2⟩
      · filter_upwards [hW₀.compl.2.mem_nhds hvW] with u hu
        exact fun h' => hu h'.1
    · rw [isOpen_iff_mem_nhds]
      intro v hv
      filter_upwards [hc.loc v hv.1] with u hu
      exact ⟨hu.1, hu.2.trans hv.2⟩
  have himg : ∀ i, h i '' {v | v ∈ W₀ ∧ c v = (i, true)} = {v | v ∈ W₀ ∧ c v = (i, false)} := by
    intro i
    ext v
    constructor
    · rintro ⟨u, ⟨huW, hu⟩, rfl⟩
      have h1 := hc.inv u huW
      have h2 := hc.mem u huW
      rw [hu] at h1 h2
      exact ⟨h2, h1⟩
    · rintro ⟨hvW, hv⟩
      have h1 := hc.inv v hvW
      have h2 := hc.dom v hvW
      have h3 := hc.mem v hvW
      rw [hv] at h1 h2 h3
      exact ⟨(h i).symm v, ⟨h3, h1⟩, (h i).toPartialEquiv.right_inv h2⟩
  have hpiece : ∀ s v, v ∈ piece h (fun i => {v | v ∈ W₀ ∧ c v = (i, true)}) s ↔
      v ∈ W₀ ∧ c v = s := by
    rintro ⟨i, _ | _⟩ v
    · change v ∈ h i '' {v | v ∈ W₀ ∧ c v = (i, true)} ↔ _
      rw [himg i]
      exact Iff.rfl
    · exact Iff.rfl
  refine ⟨fun i => {v | v ∈ W₀ ∧ c v = (i, true)}, fun i => ⟨?_, hcl _, ?_⟩,
    fun s v hv => ((hpiece s v).1 hv).1, fun v hv =>
      ⟨c v, (hpiece _ _).2 ⟨hv, rfl⟩, fun s hs => ((hpiece _ _).1 hs).2.symm⟩⟩
  · rintro v ⟨hvW, hv⟩
    have h2 := hc.dom v hvW
    rw [hv] at h2
    exact h2
  · rw [himg i]
    exact hcl _

/-- **Theorem O (clopen Tutte theorem).** On a countable regular Hausdorff space, under (LS), a
positive Tutte margin gives clopen sets `P i` in the domains of the `h i` such that every vertex
lies in exactly one of the sets `P i`, `h i (P i)`. -/
theorem theoremO [T2Space V] [RegularSpace V] [Countable V] (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {e : ℝ} (he : 0 < e)
    (hT : TutteMargin (labelGraph h) Set.univ e) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s := by
  obtain ⟨c, hc⟩ := clopen_tutte_labels (signed h hne hLS) he (by rw [signed_graph]; exact hT)
  obtain ⟨P, hP, _, huniq⟩ := pieces_of_matching h hne hLS isClopen_univ hc
  exact ⟨P, hP, fun v => huniq v (Set.mem_univ v)⟩

/-- **Theorem O on a clopen subset** `W₀` of the space, for the edges with both ends in `W₀`. -/
theorem theoremO_on [Nonempty ι] [T2Space V] [RegularSpace V] [Countable V]
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {W₀ : Set V} (hW₀ : IsClopen W₀) {e : ℝ} (he : 0 < e) (hT : TutteMargin (labelGraph h) W₀ e) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      (∀ s, piece h P s ⊆ W₀) ∧ ∀ v ∈ W₀, ∃! s, v ∈ piece h P s := by
  obtain ⟨c, hc⟩ := clopen_tutte_labels_on (signed h hne hLS) hW₀ he
    (by rw [signed_graph]; exact hT)
  exact pieces_of_matching h hne hLS hW₀ hc

end TheoremO

section Lemma31

variable {V : Type*} {G : SimpleGraph V} {A : Set V}

/-- **Lemma 3.1, first half.** A two-sided Hall margin `η` gives Tutte margin `η / (2 + η)`. The
sides can be arbitrary sets. -/
theorem tutteMargin_of_hallMargin (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ}
    (hη : 0 ≤ η) (hH : HallMargin G A η) : TutteMargin G Set.univ (η / (2 + η)) := by
  classical
  intro S C _ hC
  -- the count on one side, for the components in `D`
  have side : ∀ (q q' : V → Prop) [DecidablePred q] [DecidablePred q'],
      (∀ x y, G.Adj x y → q x → q' y) →
      (∀ E : Finset V, (∀ x ∈ E, q x) →
        (1 + η) * (E.card : ℝ) ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard) →
      ∀ D ⊆ C, (1 + η) * ∑ c ∈ D, ((c.filter q).card : ℝ) ≤
        (S.filter q').card + ∑ c ∈ D, ((c.filter q').card : ℝ) := by
    intro q q' _ _ hq hHq D hD
    have hdisj : ∀ (r : V → Prop) [DecidablePred r],
        (D.biUnion fun c => c.filter r).card = ∑ c ∈ D, (c.filter r).card := fun r _ =>
      Finset.card_biUnion fun c hc d hd hcd => Finset.disjoint_left.2 fun x hxc hxd =>
        hcd ((hC c (hD hc)).eq_of_mem (hC d (hD hd)) (Finset.mem_filter.1 hxc).1
          (Finset.mem_filter.1 hxd).1)
    have h1 := hHq (D.biUnion fun c => c.filter q) (fun x hx => by
      obtain ⟨c, _, hx⟩ := Finset.mem_biUnion.1 hx
      exact (Finset.mem_filter.1 hx).2)
    have h2 : {y | ∃ x ∈ D.biUnion (fun c => c.filter q), G.Adj x y} ⊆
        ((S.filter q' ∪ D.biUnion (fun c => c.filter q') : Finset V) : Set V) := by
      rintro y ⟨x, hx, hxy⟩
      obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hxc, hxq⟩ := Finset.mem_filter.1 hx
      have hy : q' y := hq x y hxy hxq
      rcases (hC c (hD hc)).closed x hxc y (Set.mem_univ y) hxy with h | h
      · exact Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨h, hy⟩⟩))
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hy⟩))
    have h3 := Set.ncard_le_ncard h2 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h3
    have h4 := h3.trans (Finset.card_union_le _ _)
    rw [hdisj] at h4
    rw [hdisj] at h1
    push_cast at h1
    refine h1.trans ?_
    exact_mod_cast h4
  have hab : ∀ c : Finset V,
      (c.filter (fun x => x ∈ A)).card + (c.filter (fun x => x ∉ A)).card = c.card := fun c => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not c c _),
      Finset.filter_union_filter_not_eq]
  let CA := C.filter (fun c => (c.filter (fun x => x ∉ A)).card < (c.filter (fun x => x ∈ A)).card)
  let CB := C.filter
    (fun c => ¬ (c.filter (fun x => x ∉ A)).card < (c.filter (fun x => x ∈ A)).card)
  have h1 := side (fun x => x ∈ A) (fun x => x ∉ A) (fun x y hxy => (hbip x y hxy).1)
    (fun E hE => hH E (Or.inl hE)) CA (Finset.filter_subset _ _)
  have h2 := side (fun x => x ∉ A) (fun x => x ∈ A)
    (fun x y hxy hx => by_contra fun hy => hx ((hbip x y hxy).2 hy))
    (fun E hE => hH E (Or.inr hE)) CB (Finset.filter_subset _ _)
  have h3 : (∑ c ∈ CA, ((c.filter (fun x => x ∉ A)).card : ℝ)) + CA.card ≤
      ∑ c ∈ CA, ((c.filter (fun x => x ∈ A)).card : ℝ) := by
    have h : ∑ c ∈ CA, ((c.filter (fun x => x ∉ A)).card + 1) ≤
        ∑ c ∈ CA, (c.filter (fun x => x ∈ A)).card :=
      Finset.sum_le_sum fun c hc => (Finset.mem_filter.1 hc).2
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones] at h
    exact_mod_cast h
  have h4 : (∑ c ∈ CB, ((c.filter (fun x => x ∈ A)).card : ℝ)) + CB.card ≤
      ∑ c ∈ CB, ((c.filter (fun x => x ∉ A)).card : ℝ) := by
    have h : ∑ c ∈ CB, ((c.filter (fun x => x ∈ A)).card + 1) ≤
        ∑ c ∈ CB, (c.filter (fun x => x ∉ A)).card := by
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨hcC, hlt⟩ := Finset.mem_filter.1 hc
      have hodd := Nat.odd_iff.1 (hC c hcC).odd
      have := hab c
      omega
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones] at h
    exact_mod_cast h
  have h5 : ∑ c ∈ C, (c.card : ℝ) =
      (∑ c ∈ CA, ((c.filter (fun x => x ∈ A)).card : ℝ) +
        ∑ c ∈ CA, ((c.filter (fun x => x ∉ A)).card : ℝ)) +
      (∑ c ∈ CB, ((c.filter (fun x => x ∈ A)).card : ℝ) +
        ∑ c ∈ CB, ((c.filter (fun x => x ∉ A)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not C
        (fun c => (c.filter (fun x => x ∉ A)).card < (c.filter (fun x => x ∈ A)).card)]
    congr 1 <;> exact Finset.sum_congr rfl fun c _ => by rw [← hab c]; push_cast; ring
  have h6 : (C.card : ℝ) = CA.card + CB.card := by
    have h := Finset.sum_filter_add_sum_filter_not C
      (fun c => (c.filter (fun x => x ∉ A)).card < (c.filter (fun x => x ∈ A)).card)
      (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.symm
  have h7 : (S.card : ℝ) =
      (S.filter (fun x => x ∈ A)).card + (S.filter (fun x => x ∉ A)).card := by
    exact_mod_cast (hab S).symm
  obtain ⟨fA, hfA⟩ : ∃ z, z = ∑ c ∈ CA, ((c.filter (fun x => x ∈ A)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨gA, hgA⟩ : ∃ z, z = ∑ c ∈ CA, ((c.filter (fun x => x ∉ A)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨fB, hfB⟩ : ∃ z, z = ∑ c ∈ CB, ((c.filter (fun x => x ∉ A)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨gB, hgB⟩ : ∃ z, z = ∑ c ∈ CB, ((c.filter (fun x => x ∈ A)).card : ℝ) := ⟨_, rfl⟩
  rw [← hfA, ← hgA] at h1 h3
  rw [← hfB, ← hgB] at h2 h4
  rw [← hfA, ← hgA, ← hfB, ← hgB] at h5
  have h8 : 0 ≤ η * ((fA + fB) - (gA + gB) - C.card) := mul_nonneg hη (by linarith)
  rw [h5, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Lemma 3.1, second half.** A Tutte margin `e > 0` satisfies `e < 1` and gives Hall margin
`2 e / (1 - e)`. -/
theorem hallMargin_of_tutteMargin [Nonempty V] (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (hlf : ∀ x, {y | G.Adj x y}.Finite) {e : ℝ} (he : 0 < e) (hT : TutteMargin G Set.univ e) :
    e < 1 ∧ HallMargin G A (2 * e / (1 - e)) := by
  classical
  have key : ∀ E : Finset V, ((∀ x ∈ E, x ∈ A) ∨ ∀ x ∈ E, x ∉ A) →
      (1 + e) * (E.card : ℝ) ≤ (1 - e) * {y | ∃ x ∈ E, G.Adj x y}.ncard := by
    intro E hE
    have hfin : {y | ∃ x ∈ E, G.Adj x y}.Finite :=
      (E.finite_toSet.biUnion fun x _ => hlf x).subset (by
        rintro y ⟨x, hx, h⟩
        exact Set.mem_biUnion (Finset.mem_coe.2 hx) h)
    have hind : ∀ x ∈ E, ∀ y ∈ E, ¬ G.Adj x y := by
      intro x hx y hy h
      have h' := hbip x y h
      rcases hE with hE | hE
      · exact (h'.1 (hE x hx)) (hE y hy)
      · exact hE x hx (h'.2 (hE y hy))
    have h1 := hT hfin.toFinset (E.image fun x => {x}) (fun _ _ => Set.mem_univ _) (by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      refine ⟨by simp, fun _ _ => Set.mem_univ _, ?_, ?_, ?_⟩
      · intro y hy hyN
        rw [Finset.mem_singleton.1 hy] at hyN
        obtain ⟨z, hz, hzx⟩ := hfin.mem_toFinset.1 hyN
        exact hind z hz x hx hzx
      · refine connected_of_spread ⟨x, Finset.mem_singleton_self x⟩ ?_
        rintro p ⟨a, ha, hpa⟩ _ y hy
        rw [Finset.mem_singleton.1 hy, ← Finset.mem_singleton.1 ha]
        exact hpa
      · intro y hy z _ hyz
        rw [Finset.mem_singleton.1 hy] at hyz
        exact Or.inr (hfin.mem_toFinset.2 ⟨x, hx, hyz⟩))
    rw [Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h),
      ← Set.ncard_eq_toFinset_card _ hfin] at h1
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  have he1 : e < 1 := by
    by_contra hge
    obtain ⟨v⟩ := ‹Nonempty V›
    have h := key {v} (by
      by_cases hv : v ∈ A
      · exact Or.inl fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hv
      · exact Or.inr fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hv)
    have h0 : (0 : ℝ) ≤ {y | ∃ x ∈ ({v} : Finset V), G.Adj x y}.ncard := Nat.cast_nonneg _
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h
    nlinarith
  refine ⟨he1, fun E hE => ?_⟩
  have h1 : (0 : ℝ) < 1 - e := by linarith
  have h2 : 1 + 2 * e / (1 - e) = (1 + e) / (1 - e) := by
    field_simp
    ring
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ h1]
  linarith [key E hE]

end Lemma31

section TheoremA

variable {V ι : Type*} [TopologicalSpace V]

/-- **Theorem A (clopen Hall theorem).** The labels go from `A` to its complement and satisfy (L),
which here is (LS). A strict Hall inequality on both sides gives clopen sets `P i` in the domains
such that the `P i` partition `A` and the `h i (P i)` partition the other side. The two
sides are clopen, because every point of `A` has a neighbor. -/
theorem theoremA [T2Space V] [RegularSpace V] [Countable V] {A : Set V}
    (h : ι → PartialHomeomorph V V) (hdom : ∀ i, (h i).source ⊆ A)
    (hran : ∀ i, (h i).target ⊆ Aᶜ) (hLS : LS h) {η : ℝ} (hη : 0 < η)
    (hH : HallMargin (labelGraph h) A η) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      (∀ a ∈ A, ∃! i, a ∈ P i) ∧ ∀ b ∉ A, ∃! i, b ∈ h i '' P i := by
  have hmap : ∀ i, ∀ x ∈ (h i).source, h i x ∈ (h i).target := fun i x hx =>
    (h i).toPartialEquiv.map_source hx
  have hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x := fun i x hx e =>
    hran i (hmap i x hx) (by rw [e]; exact hdom i hx)
  have hbip : ∀ x y, (labelGraph h).Adj x y → (x ∈ A ↔ y ∉ A) := by
    rintro x y ⟨_, ⟨i, hx, rfl⟩ | ⟨i, hy, rfl⟩⟩
    · exact ⟨fun _ => hran i (hmap i x hx), fun _ => hdom i hx⟩
    · exact ⟨fun hx => absurd hx (hran i (hmap i y hy)), fun hn => absurd (hdom i hy) hn⟩
  obtain ⟨P, hP, huniq⟩ := theoremO h hne hLS (by positivity)
    (tutteMargin_of_hallMargin hbip hη.le hH)
  have himg : ∀ i, ∀ b ∈ h i '' P i, b ∉ A := by
    rintro i _ ⟨x, hx, rfl⟩
    exact hran i (hmap i x ((hP i).1 hx))
  refine ⟨P, hP, fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨⟨i, _ | _⟩, hs, hu⟩ := huniq a
    · exact absurd ha (himg i a hs)
    · exact ⟨i, hs, fun j hj => congrArg Prod.fst (hu (j, true) hj)⟩
  · obtain ⟨⟨i, _ | _⟩, hs, hu⟩ := huniq b
    · exact ⟨i, hs, fun j hj => congrArg Prod.fst (hu (j, false) hj)⟩
    · exact absurd (hdom i ((hP i).1 hs)) hb

end TheoremA

end Paper1
