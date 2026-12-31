import Paper4.Gaps

/-!
# Paper 4: the exact constrained minimum (Section 13.3) and Theorem 19 (a)–(c)
-/

namespace Paper4

open Topology
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]

section Upper

variable [ContinuousConstSMul Γ X]

theorem isClopen_smul {U : Set X} (hU : IsClopen U) (g : Γ) : IsClopen (g • U) := by
  rw [← Set.preimage_smul_inv]
  exact hU.preimage (continuous_const_smul g⁻¹)

/-- The slots of the construction: two for the first copy, `c` for each of the other `m'` copies. -/
abbrev Slot (m' c : ℕ) := Bool ⊕ (Fin m' × Fin c)

/-- The copy to which a slot belongs. -/
def slotRow {m' c : ℕ} : Slot m' c → Fin (m' + 1) := Sum.elim (fun _ => 0) fun p => p.1.succ

/-- **The construction (95).** One level of the gap of `γ ^ (m' c)` is used for each slot of the copies
other than the first. The first copy gets the pieces `X \ γ ^ (m' c) • U` and `U`. -/
theorem exists_packing (m' : ℕ) {c : ℕ} (h : CoveredBy Γ X c) :
    ∃ (s : Slot m' c → Γ) (P : Slot m' c → Set X), IsPacking Set.univ slotRow s P ∧ ∀ i, IsClopen (P i) := by
  obtain ⟨γ, W, g, ⟨U, hU, hUγ, rfl⟩, hg⟩ := h
  -- the clopen sets `A i` partition `X`
  let A : Fin c → Set X := fun i => {y | y ∈ g i • (γ • U \ U) ∧ ∀ i' < i, y ∉ g i' • (γ • U \ U)}
  have hA : ∀ y, ∃! i, y ∈ A i := by
    intro y
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin c))
      {i | y ∈ g i • (γ • U \ U)} (hg y)
    refine ⟨i, ⟨hi, fun i' hi' h' => hmin i' h' hi'⟩, ?_⟩
    rintro i' ⟨h1, h2⟩
    rcases lt_trichotomy i' i with h3 | h3 | h3
    · exact absurd h3 (hmin i' h1)
    · exact h3
    · exact absurd hi (h2 i h3)
  have hW : IsClopen (γ • U \ U) := (isClopen_smul hU γ).diff hU
  have hAc : ∀ i, IsClopen (A i) := by
    intro i
    have h1 : A i = g i • (γ • U \ U) \ ⋃ i' : {i' // i' < i}, g i' • (γ • U \ U) := by
      ext y
      simp [A]
    rw [h1]
    exact (isClopen_smul hW _).diff (isClopen_iUnion_of_finite fun i' => isClopen_smul hW _)
  let κ : Fin m' × Fin c → ℕ := fun p => (finProdFinEquiv p : ℕ)
  have hκ : ∀ p, κ p < m' * c := fun p => (finProdFinEquiv p).2
  have hκi : Function.Injective κ := Fin.val_injective.comp finProdFinEquiv.injective
  let s : Slot m' c → Γ := Sum.elim (fun b => cond b 1 (γ ^ (m' * c))) fun p => g p.2 * (γ ^ κ p)⁻¹
  let P : Slot m' c → Set X := Sum.elim (fun b => cond b (γ ^ (m' * c) • U)ᶜ U)
    fun p => (fun x => (g p.2 * (γ ^ κ p)⁻¹) • x) ⁻¹' A p.2
  have hlevel : ∀ p x, x ∈ P (Sum.inr p) → x ∈ γ ^ κ p • (γ • U \ U) := by
    intro p x hx
    have h1 : (g p.2 * (γ ^ κ p)⁻¹) • x ∈ g p.2 • (γ • U \ U) := hx.1
    rw [mul_smul, Set.smul_mem_smul_set_iff] at h1
    exact Set.mem_smul_set_iff_inv_smul_mem.2 h1
  have h0 : U ⊆ γ ^ (m' * c) • U := by
    have h1 := pow_smul_mono hUγ (Nat.zero_le (m' * c))
    rwa [pow_zero, one_smul] at h1
  have hin : ∀ p x, x ∈ P (Sum.inr p) → x ∈ γ ^ (m' * c) • U ∧ x ∉ U := by
    intro p x hx
    have h1 := mem_level.1 (hlevel p x hx)
    refine ⟨pow_smul_mono hUγ (hκ p) h1.1, fun h2 => h1.2 ?_⟩
    have h3 := pow_smul_mono hUγ (Nat.zero_le (κ p))
    rw [pow_zero, one_smul] at h3
    exact h3 h2
  refine ⟨s, P, ⟨fun i => Set.subset_univ _, ?_, fun _ _ _ => Set.mem_univ _, ?_⟩, ?_⟩
  · -- the pieces are disjoint
    rintro x ((_ | _) | p) ((_ | _) | p') h1 h2
    · rfl
    · exact absurd (h0 h1) h2
    · exact absurd h1 (hin p' x h2).2
    · exact absurd (h0 h2) h1
    · rfl
    · exact absurd (hin p' x h2).1 h1
    · exact absurd h2 (hin p x h1).2
    · exact absurd (hin p x h1).1 h2
    · rw [hκi (level_unique hUγ (hlevel p x h1) (hlevel p' x h2))]
  · -- each copy is covered once
    intro j y _
    refine Fin.cases ?_ (fun j => ?_) j
    · by_cases hy : y ∈ γ ^ (m' * c) • U
      · refine ⟨Sum.inl false, ⟨rfl, mem_pow_smul.1 hy⟩, ?_⟩
        rintro ((_ | _) | p) ⟨h1, h2⟩
        · rfl
        · change (1 : Γ)⁻¹ • y ∉ _ at h2
          rw [inv_one, one_smul] at h2
          exact absurd hy h2
        · exact absurd h1 (Fin.succ_ne_zero _)
      · refine ⟨Sum.inl true, ⟨rfl, ?_⟩, ?_⟩
        · change (1 : Γ)⁻¹ • y ∉ _
          rwa [inv_one, one_smul]
        · rintro ((_ | _) | p) ⟨h1, h2⟩
          · exact absurd (mem_pow_smul.2 h2) hy
          · rfl
          · exact absurd h1 (Fin.succ_ne_zero _)
    · have h1 : ∀ p : Fin m' × Fin c, (s (Sum.inr p))⁻¹ • y ∈ P (Sum.inr p) ↔ y ∈ A p.2 := by
        intro p
        change (g p.2 * (γ ^ κ p)⁻¹) • (g p.2 * (γ ^ κ p)⁻¹)⁻¹ • y ∈ A p.2 ↔ _
        rw [smul_inv_smul]
      obtain ⟨i, hi, hu⟩ := hA y
      refine ⟨Sum.inr (j, i), ⟨rfl, (h1 (j, i)).2 hi⟩, ?_⟩
      rintro ((_ | _) | ⟨j', i'⟩) ⟨h2, h3⟩
      · exact absurd h2.symm (Fin.succ_ne_zero _)
      · exact absurd h2.symm (Fin.succ_ne_zero _)
      · have h4 : j' = j := Fin.succ_injective _ h2
        rw [h4, hu i' ((h1 (j', i')).1 h3)]
  · rintro ((_ | _) | p)
    · exact hU
    · exact (isClopen_smul hU _).compl
    · exact (hAc p.2).preimage (continuous_const_smul _)

theorem card_slot (m' c : ℕ) : Nat.card (Slot m' c) = 2 + m' * c := by
  simp [Slot, Nat.card_eq_fintype_card]

/-- The construction, with the remainder absorbed by Lemma 20. -/
theorem exists_solution_of_coveredBy [Countable X] {m' c : ℕ} (hm : 1 ≤ m') (h : CoveredBy Γ X c) :
    ∃ (s : Slot m' c → Γ) (P : Slot m' c → Set X), IsSolution Set.univ slotRow s P ∧ ∀ i, IsClopen (P i) := by
  obtain ⟨s, P, hP, hc⟩ := exists_packing m' h
  haveI : Nontrivial (Fin (m' + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨Q, hQ, hQc⟩ := lemma20 hP hc
  exact ⟨s, Q, hQ, hQc⟩

/-- **The upper bound (95)**: if `c` translates of a gap cover the space, then `m ≥ 2` copies need at most
`2 + c (m - 1)` clopen pieces. -/
theorem minPieces_le_of_coveredBy [Countable X] {m c : ℕ} (hm : 2 ≤ m) (h : CoveredBy Γ X c) :
    minPieces Γ (Set.univ : Set X) IsClopen m ≤ (2 + (m - 1) * c : ℕ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s, P, hP, hc⟩ := exists_solution_of_coveredBy (m' := m') (by omega) h
  have h1 := hP.minPieces_le hc
  rwa [card_slot] at h1

end Upper

/-! ### Theorem 19 -/

section Main

/-- **The lower bound (94)** for the number of pieces. -/
theorem le_card_of_hasSolution [Nonempty X] {m n : ℕ} (hm : 2 ≤ m)
    (h : HasSolution Γ (Set.univ : Set X) IsClopen m n) :
    2 + ((m - 1 : ℕ) : ℕ∞) * gapNumber Γ X ≤ n ∨ 3 * m ≤ n := by
  obtain ⟨row, s, P, hP, hc⟩ := h
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  by_cases h1 : ∃ j, Nat.card {i // row i = j} = 2
  · obtain ⟨j, hj⟩ := h1
    have h2 := lower_two hP (fun i => (hc i).2) hj
    rw [Fintype.card_fin, Nat.card_fin] at h2
    exact Or.inl h2
  · push Not at h1
    have h2 := lower_three hP (fun i => (hc i).1) h1
    rw [Fintype.card_fin, Nat.card_fin] at h2
    exact Or.inr h2

omit [TopologicalSpace X] in
/-- **`p_m ≥ 2 m`** (Section 13.1), for pieces of any kind. -/
theorem two_mul_le_minPieces [Nonempty X] {m : ℕ} (hm : 2 ≤ m) {good : Set X → Prop} :
    (2 * m : ℕ) ≤ minPieces Γ (Set.univ : Set X) good m := by
  refine le_minPieces fun n h => ?_
  obtain ⟨row, s, P, hP, hc⟩ := h
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  have h1 : Finset.card (Finset.univ : Finset (Fin m)) • 2 ≤ ∑ j, Nat.card {i // row i = j} :=
    Finset.card_nsmul_le_sum _ _ _ fun j _ => two_le_row hP (fun i => (hc i).1) j
  rw [← card_eq_sum_rows row, Nat.card_fin, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  exact_mod_cast (by omega : 2 * m ≤ n)

variable [ContinuousConstSMul Γ X] [Countable X] [Nonempty X]

/-- **Theorem 19 (a).** If two translates of a gap cover the space, then `p_m = 2 m` for every `m ≥ 2`. -/
theorem theorem19_a (hc : gapNumber Γ X = 2) {m : ℕ} (hm : 2 ≤ m) :
    minPieces Γ (Set.univ : Set X) IsClopen m = (2 * m : ℕ) := by
  refine le_antisymm ?_ (two_mul_le_minPieces hm)
  refine (minPieces_le_of_coveredBy hm (coveredBy_of_eq (k := 2) hc)).trans ?_
  exact_mod_cast (by omega : 2 + (m - 1) * 2 ≤ 2 * m)

/-- **Theorem 19 (b).** If three translates of a gap are needed and suffice, then `p_m = 3 m - 1` for every
`m ≥ 2`. -/
theorem theorem19_b (hc : gapNumber Γ X = 3) {m : ℕ} (hm : 2 ≤ m) :
    minPieces Γ (Set.univ : Set X) IsClopen m = (3 * m - 1 : ℕ) := by
  refine le_antisymm ?_ (le_minPieces fun n h => ?_)
  · refine (minPieces_le_of_coveredBy hm (coveredBy_of_eq (k := 3) hc)).trans ?_
    exact_mod_cast (by omega : 2 + (m - 1) * 3 ≤ 3 * m - 1)
  · rcases le_card_of_hasSolution hm h with h1 | h1
    · rw [hc] at h1
      have h2 : 2 + (m - 1) * 3 ≤ n := by exact_mod_cast h1
      exact_mod_cast (by omega : 3 * m - 1 ≤ n)
    · exact_mod_cast (by omega : 3 * m - 1 ≤ n)

omit [ContinuousConstSMul Γ X] [Countable X] in
/-- **Theorem 19 (c), the lower bound.** If at least four translates of a gap are needed, then `p_m ≥ 3 m`
for every `m ≥ 2`. -/
theorem theorem19_c_lower (hc : 4 ≤ gapNumber Γ X) {m : ℕ} (hm : 2 ≤ m) :
    (3 * m : ℕ) ≤ minPieces Γ (Set.univ : Set X) IsClopen m := by
  refine le_minPieces fun n h => ?_
  rcases le_card_of_hasSolution hm h with h1 | h1
  · have h2 : 2 + ((m - 1 : ℕ) : ℕ∞) * 4 ≤ n := (add_le_add_right (mul_le_mul_right hc _) _).trans h1
    have h3 : 2 + (m - 1) * 4 ≤ n := by exact_mod_cast h2
    exact_mod_cast (by omega : 3 * m ≤ n)
  · exact_mod_cast h1

/-- The upper bound `p_m ≤ 3 m` from Proposition 15. -/
theorem minPieces_le_three [T2Space X] [RegularSpace X] {a b : Γ}
    (hab : IsFreeCyclic (fun t : Bool => cond t a b) X) {m : ℕ} (hm : 1 ≤ m) :
    minPieces Γ (Set.univ : Set X) IsClopen m ≤ (3 * m : ℕ) := by
  obtain ⟨s, hs⟩ := exists_isFreeCyclic hab (Fin m × Fin 3)
  obtain ⟨P, hP, hc⟩ := proposition15 hm hs
  have h1 := hP.minPieces_le hc
  rwa [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm] at h1

/-- **Theorem 19 (c).** If moreover the group contains a free subgroup of rank two in which every point
stabilizer is cyclic, then `p_m = 3 m` for every `m ≥ 2`. -/
theorem theorem19_c [T2Space X] [RegularSpace X] {a b : Γ}
    (hab : IsFreeCyclic (fun t : Bool => cond t a b) X) (hc : 4 ≤ gapNumber Γ X) {m : ℕ} (hm : 2 ≤ m) :
    minPieces Γ (Set.univ : Set X) IsClopen m = (3 * m : ℕ) :=
  le_antisymm (minPieces_le_three hab (by omega)) (theorem19_c_lower hc hm)

omit [ContinuousConstSMul Γ X] [Countable X] in
/-- If fewer than four translates of a gap are enough, then two or three are needed. -/
theorem gapNumber_eq_two_or_three (h : ¬4 ≤ gapNumber Γ X) : gapNumber Γ X = 2 ∨ gapNumber Γ X = 3 := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 h))
  have h2 := two_le_gapNumber (Γ := Γ) (X := X)
  rw [← hk] at h2 h ⊢
  have h5 : 2 ≤ k := by exact_mod_cast h2
  have h6 : ¬4 ≤ k := fun h' => h (by exact_mod_cast h')
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **No action needs six pieces for two copies and only eight for three.** -/
theorem not_six_and_eight : ¬(minPieces Γ (Set.univ : Set X) IsClopen 2 = (6 : ℕ) ∧
    minPieces Γ (Set.univ : Set X) IsClopen 3 = (8 : ℕ)) := by
  rintro ⟨h2, h3⟩
  by_cases h4 : 4 ≤ gapNumber Γ X
  · have h5 := theorem19_c_lower h4 (m := 3) (by norm_num)
    rw [h3] at h5
    exact absurd (by exact_mod_cast h5 : 3 * 3 ≤ 8) (by norm_num)
  · rcases gapNumber_eq_two_or_three h4 with h5 | h5
    · have h6 := (theorem19_a h5 (m := 2) le_rfl).symm.trans h2
      exact absurd (by exact_mod_cast h6 : 2 * 2 = 6) (by norm_num)
    · have h6 := (theorem19_b h5 (m := 2) le_rfl).symm.trans h2
      exact absurd (by exact_mod_cast h6 : 3 * 2 - 1 = 6) (by norm_num)

/-- **The three cases** for the actions in Proposition 15: the least number of clopen pieces is `2 m` for all
`m ≥ 2`, or `3 m - 1` for all `m ≥ 2`, or `3 m` for all `m ≥ 2`. -/
theorem three_cases [T2Space X] [RegularSpace X] {a b : Γ}
    (hab : IsFreeCyclic (fun t : Bool => cond t a b) X) :
    (∀ m ≥ 2, minPieces Γ (Set.univ : Set X) IsClopen m = (2 * m : ℕ)) ∨
      (∀ m ≥ 2, minPieces Γ (Set.univ : Set X) IsClopen m = (3 * m - 1 : ℕ)) ∨
        ∀ m ≥ 2, minPieces Γ (Set.univ : Set X) IsClopen m = (3 * m : ℕ) := by
  by_cases h4 : 4 ≤ gapNumber Γ X
  · exact Or.inr (Or.inr fun m hm => theorem19_c hab h4 hm)
  · rcases gapNumber_eq_two_or_three h4 with h5 | h5
    · exact Or.inl fun m hm => theorem19_a h5 hm
    · exact Or.inr (Or.inl fun m hm => theorem19_b h5 hm)

/-- `X` can be cut into `n` nonempty clopen pieces that are rearranged into `m` copies, and one of the copies
is made from exactly two pieces. -/
def HasSolutionWithPair (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] (m n : ℕ) : Prop :=
  ∃ (row : Fin n → Fin m) (s : Fin n → Γ) (P : Fin n → Set X), IsSolution Set.univ row s P ∧
    (∀ i, (P i).Nonempty ∧ IsClopen (P i)) ∧ ∃ j, Nat.card {i // row i = j} = 2

/-- **The exact constrained minimum.** Among the decompositions in which some copy is made from two pieces
the least number of pieces is `2 + c (m - 1)`, where `⊤` means that there is no such decomposition. -/
theorem constrained_minimum {m : ℕ} (hm : 2 ≤ m) :
    ⨅ (n : ℕ) (_ : HasSolutionWithPair Γ X m n), (n : ℕ∞) =
      2 + ((m - 1 : ℕ) : ℕ∞) * gapNumber Γ X := by
  refine le_antisymm ?_ (le_iInf₂ fun n h => ?_)
  · by_cases htop : gapNumber Γ X = ⊤
    · rw [htop, ENat.mul_top (by exact_mod_cast (by omega : m - 1 ≠ 0)), add_top]
      exact le_top
    · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 htop
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨s, P, hP, hPc⟩ := exists_solution_of_coveredBy (m' := m') (by omega) (coveredBy_of_eq hc.symm)
      haveI : Nontrivial (Fin (m' + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      have hR := hP.restrict
      let e := (Finite.equivFin {i // (P i).Nonempty}).symm
      have hE := hR.reindex e (Equiv.refl _)
      have h1 : HasSolutionWithPair Γ X (m' + 1) (Nat.card {i // (P i).Nonempty}) := by
        refine ⟨_, _, _, hE, fun i => ⟨(e i).2, hPc _⟩, 0, le_antisymm ?_ (two_le_row hE (fun i => (e i).2) 0)⟩
        -- the first row has at most two slots
        have h2 : ∀ i : {i // slotRow ((e i : {i // (P i).Nonempty}) : Slot m' c) = 0},
            ∃ b, ((e i.1 : {i // (P i).Nonempty}) : Slot m' c) = Sum.inl b := by
          rintro ⟨i, hi⟩
          rcases h3 : ((e i : {i // (P i).Nonempty}) : Slot m' c) with b | p
          · exact ⟨b, rfl⟩
          · rw [h3] at hi
            exact absurd hi (Fin.succ_ne_zero _)
        choose b hb using h2
        have h4 : Function.Injective b := by
          intro i i' h5
          have h6 : ((e i.1 : {i // (P i).Nonempty}) : Slot m' c) = (e i'.1 : {i // (P i).Nonempty}) := by
            rw [hb, hb, h5]
          exact Subtype.ext (e.injective (Subtype.ext h6))
        have h5 := Nat.card_le_card_of_injective b h4
        rwa [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h5
      refine (iInf₂_le _ h1).trans ?_
      rw [← hc]
      have h2 := Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun i => (P i).Nonempty))
      rw [card_slot] at h2
      exact_mod_cast h2
  · obtain ⟨row, s, P, hP, hPc, j, hj⟩ := h
    have h2 := lower_two hP (fun i => (hPc i).2) hj
    rwa [Fintype.card_fin, Nat.card_fin] at h2

end Main

end Paper4
