import Paper4.Rows
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Paper 4: how many different motions? (Theorem 17 (c) and the end of Section 13.4)

For a motion `g` let `movedBy s P g` be the union of the pieces that are moved by `g`. For every point there are exactly `m` motions `g`
such that `g • movedBy s P g` contains it. This is statement (90). If only `m + 1` motions are used, then every point lies outside
exactly one of these images. This gives a decomposition with two pieces for each copy.
-/

namespace Paper4

variable {Γ Z J ι : Type*} [Group Γ] [MulAction Γ Z] {B : Set Z} {row : ι → J} {s : ι → Γ} {P : ι → Set Z}

/-- The union of the pieces that are moved by `g`. -/
def movedBy (s : ι → Γ) (P : ι → Set Z) (g : Γ) : Set Z := {x | ∃ i, s i = g ∧ x ∈ P i}

/-- The sets that belong to different motions are disjoint. -/
theorem IsPacking.movedBy_unique (h : IsPacking B row s P) {g g' : Γ} {x : Z} (hx : x ∈ movedBy s P g) (hx' : x ∈ movedBy s P g') :
    g = g' := by
  obtain ⟨i, rfl, hi⟩ := hx
  obtain ⟨i', rfl, hi'⟩ := hx'
  rw [h.disjoint x i i' hi hi']

/-- If the pieces are disjoint and `y` lies in an image for every copy, then `y` belongs to at least `m` of the sets `g • movedBy s P g`. -/
theorem card_le_ncard_movedBy [Finite ι] (hd : ∀ x i i', x ∈ P i → x ∈ P i' → i = i') {y : Z}
    (hy : ∀ j, ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ P i) : Nat.card J ≤ {g : Γ | g⁻¹ • y ∈ movedBy s P g}.ncard := by
  choose c hc hc' using hy
  have hinj : Function.Injective fun j => s (c j) := fun j j' e => by
    have e' : s (c j) = s (c j') := e
    have h1 := hc' j
    rw [e'] at h1
    rw [← hc j, ← hc j', hd _ _ _ h1 (hc' j')]
  have hfin : {g : Γ | g⁻¹ • y ∈ movedBy s P g}.Finite := (Set.finite_range s).subset (by
    rintro g ⟨i, hi, -⟩
    exact ⟨i, hi⟩)
  rw [← Nat.card_range_of_injective hinj, Nat.card_coe_set_eq]
  refine Set.ncard_le_ncard ?_ hfin
  rintro _ ⟨j, rfl⟩
  exact ⟨c j, rfl, hc' j⟩

/-- **Statement (90).** Every point `y` of `B` belongs to exactly `m` of the sets `g • movedBy s P g`. Indeed for every copy exactly one
piece is moved onto a set that contains `y`, and different copies give different motions. -/
theorem IsPacking.ncard_movedBy (h : IsPacking B row s P) {y : Z} (hy : y ∈ B) :
    {g : Γ | g⁻¹ • y ∈ movedBy s P g}.ncard = Nat.card J := by
  choose c hc hu using fun j => h.target j y hy
  have hinj : Function.Injective fun j => s (c j) := fun j j' e => by
    have e' : s (c j) = s (c j') := e
    have h1 := (hc j).2
    rw [e'] at h1
    have h2 := h.disjoint _ _ _ h1 (hc j').2
    rw [← (hc j).1, ← (hc j').1, h2]
  rw [← Nat.card_range_of_injective hinj, Nat.card_coe_set_eq]
  congr 1
  ext g
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact ⟨row i, congrArg s (hu (row i) i ⟨rfl, hi⟩).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨c j, rfl, (hc j).2⟩

/-- **How many motions?** A decomposition of a nonempty set into `m ≥ 2` copies uses at least `m + 1` motions. If it uses exactly
`m + 1`, there is a decomposition with two pieces `Q (j, true)` and `Q (j, false)` for each copy `j`, moved by the identity and by one
further element `γ j`. If the group acts by homeomorphisms and the given pieces are clopen, then the new pieces are clopen. -/
theorem few_motions [Finite ι] [Fintype J] [Nonempty Z] (hJ : 2 ≤ Fintype.card J) (h : IsSolution Set.univ row s P) :
    Fintype.card J + 1 ≤ (Set.range s).ncard ∧ ((Set.range s).ncard = Fintype.card J + 1 →
      ∃ (γ : J → Γ) (Q : J × Bool → Set Z),
        IsSolution Set.univ Prod.fst (fun i : J × Bool => cond i.2 1 (γ i.1)) Q ∧
          ∀ [TopologicalSpace Z] [ContinuousConstSMul Γ Z], (∀ i, IsClopen (P i)) → ∀ i, IsClopen (Q i)) := by
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset Γ, S = (Set.finite_range s).toFinset := ⟨_, rfl⟩
  have hsS : ∀ i, s i ∈ S := fun i => by
    rw [hSdef]
    exact (Set.finite_range s).mem_toFinset.2 ⟨i, rfl⟩
  rw [Set.ncard_eq_toFinset_card _ (Set.finite_range s), ← hSdef]
  let M : Γ → Set Z := movedBy s P
  have hle : ∀ y : Z, (S.filter fun g => g⁻¹ • y ∈ M g).card = Fintype.card J := fun y => by
    rw [← Nat.card_eq_fintype_card, ← h.toIsPacking.ncard_movedBy (Set.mem_univ y), ← Set.ncard_coe_finset]
    congr 1
    ext g
    rw [Finset.coe_filter]
    refine ⟨fun hg => hg.2, fun hg => ⟨?_, hg⟩⟩
    obtain ⟨i, rfl, -⟩ := hg
    exact hsS i
  constructor
  · obtain ⟨y⟩ := ‹Nonempty Z›
    have h1 : Fintype.card J ≤ S.card := by
      rw [← hle y]
      exact Finset.card_filter_le _ _
    rcases h1.lt_or_eq with h2 | h2
    · exact h2
    · exfalso
      -- then every motion moves every point
      have h3 : ∀ g ∈ S, ∀ x : Z, x ∈ M g := by
        intro g hg x
        have h4 : S.filter (fun g' => g'⁻¹ • (g • x) ∈ M g') = S :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hle, h2])
        have h5 := (Finset.mem_filter.1 (h4.symm ▸ hg)).2
        simpa using h5
      obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      exact hne (h.movedBy_unique (h3 g hg y) (h3 g' hg' y))
  · intro hS
    obtain ⟨g₀, hg₀⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    -- exactly one motion does not reach a given point
    have hone : ∀ y : Z, ∃! g, g ∈ S ∧ g⁻¹ • y ∉ M g := by
      intro y
      have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun g => g⁻¹ • y ∈ M g)
      rw [hle y, hS] at h1
      obtain ⟨g, hg⟩ := Finset.card_eq_one.1 (by omega :
        (S.filter fun g => ¬g⁻¹ • y ∈ M g).card = 1)
      have h2 : ∀ g', g' ∈ S ∧ g'⁻¹ • y ∉ M g' ↔ g' = g := fun g' => by
        rw [← Finset.mem_filter (p := fun g => ¬g⁻¹ • y ∈ M g), hg, Finset.mem_singleton]
      exact ⟨g, (h2 g).2 rfl, fun g' hg' => (h2 g').1 hg'⟩
    have hcard : Fintype.card J = Fintype.card (S.erase g₀) := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hg₀]
      omega
    let e : J ≃ (S.erase g₀) := Fintype.equivOfCardEq hcard
    have he : ∀ j, (e j : Γ) ∈ S ∧ (e j : Γ) ≠ g₀ := fun j =>
      ⟨Finset.mem_of_mem_erase (e j).2, Finset.ne_of_mem_erase (e j).2⟩
    let γ : J → Γ := fun j => g₀⁻¹ * e j
    let Q : J × Bool → Set Z := fun i =>
      if i.2 then {x | (γ i.1)⁻¹ • x ∉ M (e i.1)} else M (e i.1)
    have hQt : ∀ j x, x ∈ Q (j, true) ↔ (e j : Γ)⁻¹ • g₀ • x ∉ M (e j) := fun j x => by
      change (γ j)⁻¹ • x ∉ _ ↔ _
      simp only [γ, mul_inv_rev, inv_inv, mul_smul]
    have hQf : ∀ j x, x ∈ Q (j, false) ↔ x ∈ M (e j) := fun j x => Iff.rfl
    refine ⟨γ, Q, ⟨⟨fun i => Set.subset_univ _, ?_, fun _ _ _ => Set.mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · -- the sets are pairwise disjoint
      have hmix : ∀ x j j', x ∈ Q (j, true) → x ∈ Q (j', false) → False := by
        intro x j j' h1 h2
        have h3 : g₀⁻¹ • g₀ • x ∈ M g₀ := by
          by_contra h4
          exact (he j).2 ((hone (g₀ • x)).unique ⟨(he j).1, (hQt j x).1 h1⟩ ⟨hg₀, h4⟩)
        rw [inv_smul_smul] at h3
        exact (he j').2 (h.movedBy_unique h2 h3)
      rintro x ⟨j, b⟩ ⟨j', b'⟩ h1 h2
      cases b <;> cases b'
      · have h3 : (e j : Γ) = e j' := h.movedBy_unique h1 h2
        rw [e.injective (Subtype.ext h3)]
      · exact (hmix x j' j h2 h1).elim
      · exact (hmix x j j' h1 h2).elim
      · have h3 := (hone (g₀ • x)).unique ⟨(he j).1, (hQt j x).1 h1⟩ ⟨(he j').1, (hQt j' x).1 h2⟩
        rw [e.injective (Subtype.ext h3)]
    · -- each copy is covered once
      intro j y _
      by_cases h1 : (γ j)⁻¹ • y ∈ M (e j)
      · refine ⟨(j, false), ⟨rfl, h1⟩, ?_⟩
        rintro ⟨j', b⟩ ⟨h2, h3⟩
        change j' = j at h2
        subst h2
        cases b
        · rfl
        · exact absurd h1 (by simpa [Q] using h3)
      · refine ⟨(j, true), ⟨rfl, by simpa [Q] using h1⟩, ?_⟩
        rintro ⟨j', b⟩ ⟨h2, h3⟩
        change j' = j at h2
        subst h2
        cases b
        · exact absurd h3 h1
        · rfl
    · -- the sets cover
      intro x _
      by_cases h1 : x ∈ M g₀
      · obtain ⟨g, ⟨hg, h2⟩, _⟩ := hone (g₀ • x)
        have h3 : g ≠ g₀ := by
          rintro rfl
          exact h2 (by simpa using h1)
        obtain ⟨j, hj⟩ := e.surjective ⟨g, Finset.mem_erase.2 ⟨h3, hg⟩⟩
        refine ⟨(j, true), (hQt j x).2 ?_⟩
        rw [hj]
        exact h2
      · obtain ⟨i, hi⟩ := h.cover x (Set.mem_univ x)
        have h3 : s i ≠ g₀ := fun h4 => h1 ⟨i, h4, hi⟩
        obtain ⟨j', hj'⟩ := e.surjective ⟨s i, Finset.mem_erase.2 ⟨h3, hsS i⟩⟩
        refine ⟨(j', false), (hQf j' x).2 ?_⟩
        rw [hj']
        exact ⟨i, rfl, hi⟩
    · intro _ _ hP
      have hM : ∀ g, IsClopen (M g) := fun g => by
        have h1 : M g = ⋃ i : {i // s i = g}, P i := by
          ext x
          simp [M, movedBy]
        rw [h1]
        exact isClopen_iUnion_of_finite fun i => hP i
      rintro ⟨j, _ | _⟩
      · exact hM _
      · exact ((hM _).preimage (continuous_const_smul (γ j)⁻¹)).compl

end Paper4
