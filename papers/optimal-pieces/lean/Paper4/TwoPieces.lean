import Paper4.Theorem19
import Paper4.FewMotions
import Paper4.Itineraries

/-!
# Paper 4: two pieces per copy (Section 13.4, Proposition 22)
-/

namespace Paper4

open Topology
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]

/-- **Statement 3 of Proposition 22.** There are pairwise disjoint clopen sets `P`, `P'`, `Q`, `Q'` and
elements `γ`, `δ` with `X = P ⊔ γ • P' = Q ⊔ δ • Q'`. -/
def HasTwoPairs (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] : Prop :=
  ∃ (P P' Q Q' : Set X) (γ δ : Γ), (IsClopen P ∧ IsClopen P' ∧ IsClopen Q ∧ IsClopen Q') ∧
    (Disjoint P P' ∧ Disjoint P Q ∧ Disjoint P Q' ∧ Disjoint P' Q ∧ Disjoint P' Q' ∧ Disjoint Q Q') ∧
      (P ∪ γ • P' = Set.univ ∧ Disjoint P (γ • P')) ∧ Q ∪ δ • Q' = Set.univ ∧ Disjoint Q (δ • Q')

/-- The motions of two copies made from two pieces each: the identity and one further element. -/
abbrev pairMove (g : Bool → Γ) : Bool × Bool → Γ := fun i => cond i.2 1 (g i.1)

/-- In a row made from the identity and `g j`, the space is the disjoint union of `P (j, true)` and
`g j • P (j, false)`. -/
theorem IsPacking.pair_iff {J : Type*} {g : J → Γ} {P : J × Bool → Set X}
    (hP : IsPacking Set.univ Prod.fst (fun i : J × Bool => cond i.2 1 (g i.1)) P) (j : J) (y : X) :
    y ∈ P (j, true) ↔ (g j)⁻¹ • y ∉ P (j, false) := by
  obtain ⟨i, _, hu⟩ := hP.target j y (Set.mem_univ _)
  constructor
  · intro h1 h2
    have h3 := hu (j, true) ⟨rfl, by change (1 : Γ)⁻¹ • y ∈ _; rwa [inv_one, one_smul]⟩
    have h4 := hu (j, false) ⟨rfl, h2⟩
    exact absurd (h3.trans h4.symm) (by simp)
  · intro h1
    obtain ⟨⟨j', b⟩, ⟨h2, h3⟩, _⟩ := hP.target j y (Set.mem_univ _)
    change j' = j at h2
    subst h2
    cases b
    · exact absurd h3 h1
    · change (1 : Γ)⁻¹ • y ∈ _ at h3
      rwa [inv_one, one_smul] at h3

/-- Conversely, two disjoint pieces in each row with this property give rows of pieces. -/
theorem isPacking_of_pairs {J : Type*} {g : J → Γ} {P : J × Bool → Set X}
    (hd : ∀ x i i', x ∈ P i → x ∈ P i' → i = i') (h5 : ∀ j y, y ∈ P (j, true) ↔ (g j)⁻¹ • y ∉ P (j, false)) :
    IsPacking Set.univ Prod.fst (fun i : J × Bool => cond i.2 1 (g i.1)) P := by
  refine ⟨fun i => Set.subset_univ _, hd, fun _ _ _ => Set.mem_univ _, fun j y _ => ?_⟩
  by_cases h6 : y ∈ P (j, true)
  · refine ⟨(j, true), ⟨rfl, by change (1 : Γ)⁻¹ • y ∈ _; rwa [inv_one, one_smul]⟩, ?_⟩
    rintro ⟨j', _ | _⟩ ⟨h7, h8⟩
    · change j' = j at h7
      subst h7
      exact absurd h8 ((h5 j' y).1 h6)
    · exact Prod.ext h7 rfl
  · refine ⟨(j, false), ⟨rfl, not_not.1 fun h => h6 ((h5 j y).2 h)⟩, ?_⟩
    rintro ⟨j', _ | _⟩ ⟨h7, h8⟩
    · exact Prod.ext h7 rfl
    · change j' = j at h7
      subst h7
      change (1 : Γ)⁻¹ • y ∈ _ at h8
      rw [inv_one, one_smul] at h8
      exact absurd h8 h6

/-- Statement 3, with the four sets as the pieces of two rows. -/
theorem hasTwoPairs_iff : HasTwoPairs Γ X ↔ ∃ (g : Bool → Γ) (P : Bool × Bool → Set X),
    IsPacking Set.univ Prod.fst (pairMove g) P ∧ ∀ i, IsClopen (P i) := by
  have key : ∀ (A B : Set X) (g : Γ), (A ∪ g • B = Set.univ ∧ Disjoint A (g • B)) ↔
      ∀ y, y ∈ A ↔ g⁻¹ • y ∉ B := by
    intro A B g
    constructor
    · rintro ⟨h1, h2⟩ y
      rw [← Set.mem_smul_set_iff_inv_smul_mem]
      refine ⟨fun h => Set.disjoint_left.1 h2 h, fun h => ?_⟩
      have h3 : y ∈ A ∪ g • B := by rw [h1]; trivial
      exact h3.resolve_right h
    · intro h
      refine ⟨Set.eq_univ_of_forall fun y => ?_, Set.disjoint_left.2 fun y h1 => ?_⟩
      · by_cases h1 : y ∈ A
        · exact Or.inl h1
        · exact Or.inr (Set.mem_smul_set_iff_inv_smul_mem.2 (not_not.1 fun h2 => h1 ((h y).2 h2)))
      · rw [Set.mem_smul_set_iff_inv_smul_mem]
        exact (h y).1 h1
  constructor
  · rintro ⟨P, P', Q, Q', γ, δ, ⟨h1, h2, h3, h4⟩, ⟨d1, d2, d3, d4, d5, d6⟩, hP, hQ⟩
    let F : Bool × Bool → Set X := fun i => match i with
      | (true, true) => P
      | (true, false) => P'
      | (false, true) => Q
      | (false, false) => Q'
    refine ⟨fun b => cond b γ δ, F, isPacking_of_pairs (g := fun b => cond b γ δ) ?_ ?_, ?_⟩
    · rw [Set.disjoint_left] at d1 d2 d3 d4 d5 d6
      rintro x ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ a b
      all_goals first
        | rfl
        | exact absurd b (d1 a)
        | exact absurd a (d1 b)
        | exact absurd b (d2 a)
        | exact absurd a (d2 b)
        | exact absurd b (d3 a)
        | exact absurd a (d3 b)
        | exact absurd b (d4 a)
        | exact absurd a (d4 b)
        | exact absurd b (d5 a)
        | exact absurd a (d5 b)
        | exact absurd b (d6 a)
        | exact absurd a (d6 b)
    · rintro (_ | _) y
      · exact (key _ _ _).1 hQ y
      · exact (key _ _ _).1 hP y
    · rintro ⟨_ | _, _ | _⟩
      exacts [h4, h3, h2, h1]
  · rintro ⟨g, P, hP, hc⟩
    have h5 := hP.pair_iff
    have hd : ∀ i i', i ≠ i' → Disjoint (P i) (P i') := fun i i' hne =>
      Set.disjoint_left.2 fun x h1 h2 => hne (hP.disjoint x _ _ h1 h2)
    exact ⟨P (true, true), P (true, false), P (false, true), P (false, false), g true, g false,
      ⟨hc _, hc _, hc _, hc _⟩, ⟨hd _ _ (by simp), hd _ _ (by simp), hd _ _ (by simp), hd _ _ (by simp),
        hd _ _ (by simp), hd _ _ (by simp)⟩, (key _ _ _).2 (h5 true), (key _ _ _).2 (h5 false)⟩

/-- In a row with exactly two pieces, `X` is the disjoint union of the first piece and of a translate of the
second. -/
theorem exists_pair_of_row {ι J : Type*} {row : ι → J} {s : ι → Γ} {P : ι → Set X}
    (h : IsPacking Set.univ row s P) {j : J} (hj : Nat.card {i // row i = j} = 2) :
    ∃ i₁ i₂, i₁ ≠ i₂ ∧ row i₁ = j ∧ row i₂ = j ∧ ∀ x, x ∈ P i₁ ↔ ((s i₁)⁻¹ * s i₂)⁻¹ • x ∉ P i₂ := by
  obtain ⟨⟨i₁, h1⟩, ⟨i₂, h2⟩, h12, h3⟩ := Nat.card_eq_two_iff.1 hj
  refine ⟨i₁, i₂, fun e => h12 (Subtype.ext e), h1, h2, fun x => ?_⟩
  have honly : ∀ i, row i = j → i = i₁ ∨ i = i₂ := by
    intro i hi
    have h4 : (⟨i, hi⟩ : {i // row i = j}) ∈ ({⟨i₁, h1⟩, ⟨i₂, h2⟩} : Set {i // row i = j}) := by
      rw [h3]; trivial
    rcases h4 with h4 | h4
    · exact Or.inl (congrArg Subtype.val h4)
    · exact Or.inr (congrArg Subtype.val h4)
  obtain ⟨i, ⟨h4, h5⟩, hu⟩ := h.target j (s i₁ • x) (Set.mem_univ _)
  rw [mul_inv_rev, inv_inv, mul_smul]
  constructor
  · intro h6 h7
    have h8 := hu i₁ ⟨h1, by rwa [inv_smul_smul]⟩
    have h9 := hu i₂ ⟨h2, h7⟩
    exact h12 (Subtype.ext (h8.trans h9.symm))
  · intro h6
    rcases honly i h4 with rfl | rfl
    · rwa [inv_smul_smul] at h5
    · exact absurd h5 h6

/-- **Statement 1 implies statement 3.** -/
theorem hasTwoPairs_of_minPieces [Nonempty X] {m : ℕ} (hm : 2 ≤ m)
    (h : minPieces Γ (Set.univ : Set X) IsClopen m = (2 * m : ℕ)) : HasTwoPairs Γ X := by
  obtain ⟨row, s, P, hP, hc⟩ := exists_of_minPieces_eq h
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  -- every row has exactly two pieces
  have h1 : ∀ j, Nat.card {i // row i = j} = 2 := by
    have h2 : ∑ j : Fin m, 2 = ∑ j, Nat.card {i // row i = j} := by
      rw [← card_eq_sum_rows row, Nat.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    have h3 := (Finset.sum_eq_sum_iff_of_le fun j _ => two_le_row hP (fun i => (hc i).1) j).1 h2
    exact fun j => (h3 j (Finset.mem_univ j)).symm
  obtain ⟨i₁, i₂, h12, r1, r2, h3⟩ := exists_pair_of_row hP.toIsPacking (h1 ⟨0, by omega⟩)
  obtain ⟨i₃, i₄, h34, r3, r4, h4⟩ := exists_pair_of_row hP.toIsPacking (h1 ⟨1, by omega⟩)
  have hd : ∀ i i', i ≠ i' → Disjoint (P i) (P i') := fun i i' hne =>
    Set.disjoint_left.2 fun x h1 h2 => hne (hP.disjoint x _ _ h1 h2)
  have hr : ∀ i i', row i = ⟨0, by omega⟩ → row i' = ⟨1, by omega⟩ → i ≠ i' := by
    rintro i _ h5 h6 rfl
    rw [h5] at h6
    simp at h6
  have hu : ∀ (A B : Set X) (g : Γ), (∀ x, x ∈ A ↔ g⁻¹ • x ∉ B) →
      A ∪ g • B = Set.univ ∧ Disjoint A (g • B) := by
    intro A B g h
    refine ⟨Set.eq_univ_of_forall fun y => ?_, Set.disjoint_left.2 fun y h1 => ?_⟩
    · by_cases h1 : y ∈ A
      · exact Or.inl h1
      · exact Or.inr (Set.mem_smul_set_iff_inv_smul_mem.2 (not_not.1 fun h2 => h1 ((h y).2 h2)))
    · rw [Set.mem_smul_set_iff_inv_smul_mem]
      exact (h y).1 h1
  exact ⟨P i₁, P i₂, P i₃, P i₄, _, _, ⟨(hc _).2, (hc _).2, (hc _).2, (hc _).2⟩,
    ⟨hd _ _ h12, hd _ _ (hr _ _ r1 r3), hd _ _ (hr _ _ r1 r4), hd _ _ (hr _ _ r2 r3), hd _ _ (hr _ _ r2 r4),
      hd _ _ h34⟩, hu _ _ _ h3, hu _ _ _ h4⟩

/-- **Statement 3 implies statement 4.** The gap is `W = X \ (P ∪ P')`, and it contains `Q` and `Q'`. So
`X = W ∪ δ • W`. -/
theorem gapNumber_eq_two [Nonempty X] (h : HasTwoPairs Γ X) : gapNumber Γ X = 2 := by
  obtain ⟨P, P', Q, Q', γ, δ, ⟨_, hP', _, _⟩, ⟨d1, d2, d3, d4, d5, _⟩, ⟨hP1, hP2⟩, hQ1, _⟩ := h
  rw [Set.disjoint_left] at d1 d2 d3 d4 d5 hP2
  have hcov : ∀ x, x ∈ P ∨ x ∈ γ • P' := fun x => by
    have : x ∈ P ∪ γ • P' := by rw [hP1]; trivial
    exact this
  refine le_antisymm (gapNumber_le (k := 2) ⟨γ, γ • P' \ P', ![1, δ], ⟨P', hP', fun x hx => ?_, rfl⟩,
    fun x => ?_⟩) two_le_gapNumber
  · exact (hcov x).resolve_left fun h1 => d1 h1 hx
  · have hQW : Q ⊆ γ • P' \ P' := fun y hy =>
      ⟨(hcov y).resolve_left fun h1 => d2 h1 hy, fun h1 => d4 h1 hy⟩
    have hQW' : Q' ⊆ γ • P' \ P' := fun y hy =>
      ⟨(hcov y).resolve_left fun h1 => d3 h1 hy, fun h1 => d5 h1 hy⟩
    have h1 : x ∈ Q ∪ δ • Q' := by rw [hQ1]; trivial
    rcases h1 with h1 | h1
    · refine ⟨0, ?_⟩
      change x ∈ (1 : Γ) • _
      rw [one_smul]
      exact hQW h1
    · exact ⟨1, Set.smul_set_mono hQW' h1⟩

end Paper4
