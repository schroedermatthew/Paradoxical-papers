import Paper1.Consequences
import Paper1.Copies
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Paper 1: Baire paradoxical decompositions (Section 7.5)

A group acts on a Polish space by Borel automorphisms, and two disjoint copies of the space inject
into it by finitely many moves. Then the space can be cut into finitely many pieces with the property
of Baire that fill two copies of it, or any larger number of copies.
-/

namespace Paper1

open Topology
open scoped Pointwise

variable {Γ X J : Type*} [Group Γ] [MulAction Γ X]

/-- The graph of the moves is Borel. -/
theorem measurableSet_copyGraph [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul Γ X]
    (S : Finset Γ) :
    MeasurableSet {p : (Sheet J × X) × (Sheet J × X) | (copyGraph J S).Adj p.1 p.2} := by
  have hs : MeasurableSet {p : Sheet J × X | p.1 = Sheet.source} :=
    (MeasurableSet.of_discrete (s := ({Sheet.source} : Set (Sheet J)))).preimage measurable_fst
  have hR : MeasurableSet {p : (Sheet J × X) × (Sheet J × X) |
      p.1.1 = Sheet.source ∧ p.2.1 ≠ Sheet.source ∧ ∃ s ∈ S, s • p.1.2 = p.2.2} := by
    have h1 : MeasurableSet {p : (Sheet J × X) × (Sheet J × X) | ∃ s ∈ S, s • p.1.2 = p.2.2} := by
      have e : {p : (Sheet J × X) × (Sheet J × X) | ∃ s ∈ S, s • p.1.2 = p.2.2} =
          ⋃ s ∈ S, {p | s • p.1.2 = p.2.2} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      rw [e]
      exact S.measurableSet_biUnion fun s _ => measurableSet_eq_fun
        ((measurable_const_smul s).comp (measurable_snd.comp measurable_fst))
        (measurable_snd.comp measurable_snd)
    exact (hs.preimage measurable_fst).inter ((hs.compl.preimage measurable_snd).inter h1)
  have e : {p : (Sheet J × X) × (Sheet J × X) | (copyGraph J S).Adj p.1 p.2} =
      {p | p.1.1 = Sheet.source ∧ p.2.1 ≠ Sheet.source ∧ ∃ s ∈ S, s • p.1.2 = p.2.2} ∪
        Prod.swap ⁻¹' {p | p.1.1 = Sheet.source ∧ p.2.1 ≠ Sheet.source ∧
          ∃ s ∈ S, s • p.1.2 = p.2.2} := by
    ext p
    exact copyGraph_adj
  rw [e]
  exact hR.union (hR.preimage measurable_swap)

/-- `s` is the first move in `S` that takes `x` to `z`, for a fixed order on the group. -/
def IsFirstMove [LinearOrder Γ] (S : Finset Γ) (s : Γ) (x z : X) : Prop :=
  s ∈ S ∧ s • x = z ∧ ∀ s' ∈ S, s' • x = z → s ≤ s'

theorem exists_firstMove [LinearOrder Γ] {S : Finset Γ} {x z : X} (h : ∃ s ∈ S, s • x = z) :
    ∃ s, IsFirstMove S s x z := by
  classical
  obtain ⟨s', hs', h'⟩ := h
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (S.filter fun s => s • x = z) id
    ⟨s', Finset.mem_filter.2 ⟨hs', h'⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  exact ⟨s, h1, h2, fun g hg hgx => hmin g (Finset.mem_filter.2 ⟨hg, hgx⟩)⟩

theorem IsFirstMove.unique [LinearOrder Γ] {S : Finset Γ} {s s' : Γ} {x z : X}
    (h : IsFirstMove S s x z) (h' : IsFirstMove S s' x z) : s = s' :=
  le_antisymm (h.2.2 s' h'.1 h'.2.1) (h'.2.2 s h.1 h.2.1)

theorem measurableSet_firstMove [LinearOrder Γ] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul Γ X] (S : Finset Γ) (s : Γ) {φ ψ : X → X} (hφ : Measurable φ)
    (hψ : Measurable ψ) : MeasurableSet {x | IsFirstMove S s (φ x) (ψ x)} := by
  have h1 : ∀ g : Γ, MeasurableSet {x | g • φ x = ψ x} := fun g =>
    measurableSet_eq_fun ((measurable_const_smul g).comp hφ) hψ
  have h2 : MeasurableSet {x | ∀ s' ∈ S, s' • φ x = ψ x → s ≤ s'} := by
    have e : {x | ∀ s' ∈ S, s' • φ x = ψ x → s ≤ s'} =
        ⋂ s' ∈ S, {x | s' • φ x = ψ x → s ≤ s'} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [e]
    refine S.measurableSet_biInter fun g _ => ?_
    by_cases h : s ≤ g
    · have e2 : {x | g • φ x = ψ x → s ≤ g} = Set.univ := Set.eq_univ_of_forall fun _ _ => h
      rw [e2]
      exact MeasurableSet.univ
    · have e2 : {x | g • φ x = ψ x → s ≤ g} = {x | g • φ x = ψ x}ᶜ :=
        Set.ext fun _ => ⟨fun h2 h3 => h (h2 h3), fun h2 h3 => absurd h3 h2⟩
      rw [e2]
      exact (h1 g).compl
  exact (MeasurableSet.const (s ∈ S)).inter ((h1 s).inter h2)

/-- **From expansion to pieces with the property of Baire.** There are `m ≥ 2` target copies, and
every finite set `F` has at least `2 m |F|` images under the inverses of the moves in `S`. -/
theorem baire_decomposition [Fintype J] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableConstSMul Γ X] {S : Finset Γ} (h1 : (1 : Γ) ∈ S)
    (hJ : 2 ≤ Fintype.card J) (hS : ∀ F Z : Finset X, (∀ z ∈ F, ∀ s ∈ S, s⁻¹ • z ∈ Z) →
      2 * Fintype.card J * F.card ≤ Z.card) :
    ∃ P : Γ → J → Set X,
      (∀ s j, BaireMeasurableSet (P s j) ∧ BaireMeasurableSet ((fun x => s • x) '' P s j)) ∧
      IsDecomposition S P := by
  classical
  letI : LinearOrder Γ := IsWellOrder.linearOrder WellOrderingRel
  have hT := tutteMargin_copyGraph (X := X) h1 hJ hS
  have hlf := copyGraph_locFinite (J := J) (X := X) S
  let t : TopologicalSpace (Sheet J × X) := inferInstance
  have hP : ∀ t' ∈ ({t} : Set (TopologicalSpace (Sheet J × X))), @PolishSpace _ t' := by
    rintro _ rfl
    exact inferInstanceAs (PolishSpace (Sheet J × X))
  have hB : ∀ t' ∈ ({t} : Set (TopologicalSpace (Sheet J × X))), @BorelSpace _ t' _ := by
    rintro _ rfl
    exact inferInstanceAs (BorelSpace (Sheet J × X))
  -- Theorem B, and an ordinary matching on the other components
  obtain ⟨Y, hYm, hYi, _, hYt, M, hM⟩ := theoremB (copyGraph J S) (measurableSet_copyGraph S) hlf
    (e := 1 / (2 + 1)) (by norm_num) le_rfl
    (T_iff.2 ((cutoffMargin_one_iff (by norm_num)).2 hT)) (Set.countable_singleton t) hP hB
    (𝒞 := ∅) Set.countable_empty
  have hYi' := isInvariant_iff.1 hYi
  have hYmeag : IsMeagre Yᶜ := hYt t rfl
  obtain ⟨μ, hμ⟩ := exists_matching_of_tutte (W := Set.univ)
    (fun p _ => (hlf p).subset fun q hq => hq.2) (hT.tutte (by norm_num))
  let ρ : Sheet J × X → Sheet J × X := fun p =>
    if h : p ∈ Y then (hM.partner p h).choose else μ p
  have hρY : ∀ p, p ∈ Y → (p, ρ p) ∈ M := by
    intro p hp
    simp only [ρ, dif_pos hp]
    exact (hM.partner p hp).choose_spec.1
  have hρN : ∀ p, p ∉ Y → ρ p = μ p := fun p hp => dif_neg hp
  have hρM : ∀ p, p ∈ Y → ∀ q, ((p, q) ∈ M ↔ ρ p = q) := fun p hp q =>
    ⟨fun h => (hM.partner p hp).unique (hρY p hp) h, fun h => h ▸ hρY p hp⟩
  have hρadj : ∀ p, (copyGraph J S).Adj p (ρ p) := by
    intro p
    by_cases hp : p ∈ Y
    · exact (hM.edge _ _ (hρY p hp)).2.2
    · rw [hρN p hp]
      exact hμ.adj p (Set.mem_univ p)
  have hρinv : ∀ p, ρ (ρ p) = p := by
    intro p
    by_cases hp : p ∈ Y
    · have h2 := hρY p hp
      exact (hρM _ (hM.edge _ _ h2).2.1 p).1 (hM.symm _ _ h2)
    · have h2 : μ p ∉ Y := fun h => hp (hYi' _ _ (hμ.adj p (Set.mem_univ p)).symm h)
      rw [hρN p hp, hρN _ h2]
      exact hμ.invol p (Set.mem_univ p)
  -- the pieces, and where they go
  let P : Γ → J → Set X := fun s j =>
    {x | ρ (Sheet.source, x) = (Sheet.target j, s • x) ∧ IsFirstMove S s x (s • x)}
  have himg : ∀ s j, (fun x => s • x) '' P s j =
      {z | ρ (Sheet.target j, z) = (Sheet.source, s⁻¹ • z) ∧ IsFirstMove S s (s⁻¹ • z) z} := by
    intro s j
    ext z
    constructor
    · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
      change ρ (Sheet.target j, s • x) = (Sheet.source, s⁻¹ • s • x) ∧
        IsFirstMove S s (s⁻¹ • s • x) (s • x)
      rw [← h2, hρinv, inv_smul_smul]
      exact ⟨rfl, h3⟩
    · rintro ⟨h2, h3⟩
      refine ⟨s⁻¹ • z, ⟨?_, ?_⟩, smul_inv_smul s z⟩
      · rw [smul_inv_smul, ← h2, hρinv]
      · rwa [smul_inv_smul]
  -- a set that is Borel on the good part of one copy has the property of Baire
  have hBaire : ∀ (a : Sheet J) (C : Set X), MeasurableSet (C ∩ {x | (a, x) ∈ Y}) →
      BaireMeasurableSet C := by
    intro a C hC
    have h2 : C \ {x | (a, x) ∈ Y} ⊆ {x | (a, x) ∈ Y}ᶜ := fun x hx => hx.2
    rw [← Set.inter_union_diff C {x | (a, x) ∈ Y}]
    exact hC.baireMeasurableSet.union
      ((isMeagre_slice hYmeag a).mono h2).baireMeasurableSet
  have hcopy : ∀ a : Sheet J, Measurable fun x : X => (a, x) := fun a =>
    measurable_const.prodMk measurable_id
  refine ⟨P, fun s j => ⟨hBaire Sheet.source _ ?_, ?_⟩, fun x => ?_, fun j z => ?_⟩
  · have e : P s j ∩ {x | (Sheet.source, x) ∈ Y} = {x | (Sheet.source, x) ∈ Y} ∩
        ({x | ((Sheet.source, x), (Sheet.target j, s • x)) ∈ M} ∩
          {x | IsFirstMove S s x (s • x)}) := by
      ext x
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        exact ⟨h4, (hρM _ h4 _).2 h2, h3⟩
      · rintro ⟨h4, h2, h3⟩
        exact ⟨⟨(hρM _ h4 _).1 h2, h3⟩, h4⟩
    rw [e]
    exact (hYm.preimage (hcopy _)).inter
      ((hM.measurable.preimage ((hcopy _).prodMk ((hcopy _).comp (measurable_const_smul s)))).inter
        (measurableSet_firstMove S s measurable_id (measurable_const_smul s)))
  · rw [himg]
    refine hBaire (Sheet.target j) _ ?_
    have e : {z | ρ (Sheet.target j, z) = (Sheet.source, s⁻¹ • z) ∧
        IsFirstMove S s (s⁻¹ • z) z} ∩ {x | (Sheet.target j, x) ∈ Y} =
        {x | (Sheet.target j, x) ∈ Y} ∩
          ({z | ((Sheet.target j, z), (Sheet.source, s⁻¹ • z)) ∈ M} ∩
            {z | IsFirstMove S s (s⁻¹ • z) z}) := by
      ext x
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        exact ⟨h4, (hρM _ h4 _).2 h2, h3⟩
      · rintro ⟨h4, h2, h3⟩
        exact ⟨⟨(hρM _ h4 _).1 h2, h3⟩, h4⟩
    rw [e]
    exact (hYm.preimage (hcopy _)).inter
      ((hM.measurable.preimage
        ((hcopy _).prodMk ((hcopy _).comp (measurable_const_smul s⁻¹)))).inter
        (measurableSet_firstMove S s (measurable_const_smul s⁻¹) measurable_id))
  · -- every source point goes to one target, by its first move
    obtain ⟨j, s', hs', h2⟩ := copyGraph_adj_source.1 (hρadj (Sheet.source, x))
    obtain ⟨s, hs⟩ := exists_firstMove (z := s' • x) ⟨s', hs', rfl⟩
    refine ⟨(s, j), ⟨hs.1, ?_, ?_⟩, ?_⟩
    · rw [hs.2.1]
      exact h2
    · rw [hs.2.1]
      exact hs
    · rintro ⟨g, i⟩ ⟨_, h3, h4⟩
      have h5 := h3.symm.trans h2
      have h6 : g • x = s' • x := congrArg Prod.snd h5
      rw [h6] at h4
      exact Prod.ext (h4.unique hs) (Sheet.target_inj (congrArg Prod.fst h5))
  · -- every target point has one arrival
    obtain ⟨h2, h3⟩ := copyGraph_adj_target.1 (hρadj (Sheet.target j, z))
    obtain ⟨s, hs⟩ := exists_firstMove h3
    have h4 : ∀ g : Γ, g • (ρ (Sheet.target j, z)).2 = z →
        (ρ (Sheet.target j, z)).2 = g⁻¹ • z := fun g hg => eq_inv_smul_iff.2 hg
    refine ⟨s, ⟨hs.1, ?_⟩, ?_⟩
    · rw [himg]
      refine ⟨Prod.ext h2 (h4 s hs.2.1), ?_⟩
      rw [← h4 s hs.2.1]
      exact hs
    · rintro g ⟨_, h5⟩
      rw [himg] at h5
      have h6 : (ρ (Sheet.target j, z)).2 = g⁻¹ • z := congrArg Prod.snd h5.1
      have h7 := h5.2
      rw [← h6] at h7
      exact h7.unique hs

/-- Two disjoint copies of the space inject into it by moves in `S₀`. Then finite sets grow by a
factor of at least `2 ^ k` under `k` successive moves. -/
theorem card_smul_of_paradox [DecidableEq Γ] [DecidableEq X] {S₀ : Finset Γ} {f : Fin 2 × X → X}
    (hf : Function.Injective f) (hS₀ : ∀ p, ∃ s ∈ S₀, f p = s • p.2) (k : ℕ) (F : Finset X) :
    2 ^ k * F.card ≤ (S₀ ^ k • F).card := by
  have h1 : ∀ F : Finset X, 2 * F.card ≤ (S₀ • F).card := by
    intro F
    have h2 : ((Finset.univ : Finset (Fin 2)) ×ˢ F).image f ⊆ S₀ • F := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨s, hs, h⟩ := hS₀ p
      rw [h]
      exact Finset.smul_mem_smul hs (Finset.mem_product.1 hp).2
    have h3 := Finset.card_le_card h2
    rwa [Finset.card_image_of_injective _ hf, Finset.card_product, Finset.card_univ,
      Fintype.card_fin] at h3
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_smul]
    calc 2 * 2 ^ k * F.card = 2 * (2 ^ k * F.card) := by ring
      _ ≤ 2 * (S₀ ^ k • F).card := Nat.mul_le_mul_left _ ih
      _ ≤ _ := h1 _

/-- **Baire paradoxical decompositions** (Section 7.5). A group acts by Borel automorphisms on a
Polish space `X`, and two disjoint copies of `X` inject into `X` by finitely many group moves. For
every `m ≥ 2` there is a decomposition of `X` into `m` copies with finitely many moves, such that all
pieces and all their translates have the property of Baire. -/
theorem baire_paradox [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableConstSMul Γ X] {S₀ : Finset Γ} {f : Fin 2 × X → X} (hf : Function.Injective f)
    (hS₀ : ∀ p, ∃ s ∈ S₀, f p = s • p.2) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (S : Finset Γ) (P : Γ → Fin m → Set X),
      (∀ s j, BaireMeasurableSet (P s j) ∧ BaireMeasurableSet ((fun x => s • x) '' P s j)) ∧
      IsDecomposition S P := by
  classical
  refine ⟨insert 1 (S₀ ^ (m + 1))⁻¹, baire_decomposition (Finset.mem_insert_self _ _)
    (by rwa [Fintype.card_fin]) fun F Z hZ => ?_⟩
  have h1 : S₀ ^ (m + 1) • F ⊆ Z := by
    intro z hz
    obtain ⟨g, hg, x, hx, rfl⟩ := Finset.mem_smul.1 hz
    have h2 := hZ x hx g⁻¹ (Finset.mem_insert_of_mem (Finset.inv_mem_inv hg))
    rwa [inv_inv] at h2
  rw [Fintype.card_fin]
  calc 2 * m * F.card ≤ 2 ^ (m + 1) * F.card := by
        refine Nat.mul_le_mul_right _ ?_
        have h3 : m < 2 ^ m := Nat.lt_two_pow_self
        rw [pow_succ]
        omega
    _ ≤ (S₀ ^ (m + 1) • F).card := card_smul_of_paradox hf hS₀ _ F
    _ ≤ Z.card := Finset.card_le_card h1

end Paper1
