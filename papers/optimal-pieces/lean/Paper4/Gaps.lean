import Paper4.Remainder
import Paper4.Proposition15

/-!
# Paper 4: covering by translates of a gap (Sections 13.1 and 13.3, Theorem 19 (a)–(c))
-/

namespace Paper4

open Topology
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]

/-- **A gap** of `γ` is a set `γ • U \ U` with a clopen set `U ⊆ γ • U`. -/
def IsGap (γ : Γ) (W : Set X) : Prop := ∃ U : Set X, IsClopen U ∧ U ⊆ γ • U ∧ W = γ • U \ U

/-- `k` translates of some gap cover the space. -/
def CoveredBy (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] (k : ℕ) : Prop :=
  ∃ (γ : Γ) (W : Set X) (g : Fin k → Γ), IsGap γ W ∧ ∀ x, ∃ i, x ∈ g i • W

/-- **The number `c`** of Section 13.1: the least number of translates of a single gap that cover the space,
`⊤` if finitely many never do. -/
noncomputable def gapNumber (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] : ℕ∞ :=
  ⨅ (k : ℕ) (_ : CoveredBy Γ X k), (k : ℕ∞)

theorem gapNumber_le {k : ℕ} (h : CoveredBy Γ X k) : gapNumber Γ X ≤ k := iInf₂_le k h

theorem coveredBy_of_eq {k : ℕ} (h : gapNumber Γ X = k) : CoveredBy Γ X k := by
  classical
  by_cases hex : ∃ k, CoveredBy Γ X k
  · have h1 : gapNumber Γ X = (Nat.find hex : ℕ∞) :=
      le_antisymm (gapNumber_le (Nat.find_spec hex))
        (le_iInf₂ fun k hk => by exact_mod_cast Nat.find_min' hex hk)
    have h2 : k = Nat.find hex := by exact_mod_cast h.symm.trans h1
    rw [h2]
    exact Nat.find_spec hex
  · exfalso
    have h1 : (⊤ : ℕ∞) ≤ gapNumber Γ X := le_iInf₂ fun k hk => absurd ⟨k, hk⟩ hex
    rw [h] at h1
    exact ENat.coe_ne_top k (top_le_iff.1 h1)

/-! ### The translates of a gap are disjoint -/

section Levels

variable {γ : Γ} {U : Set X}

theorem mem_pow_smul {k : ℕ} {x : X} : x ∈ γ ^ k • U ↔ (γ ^ k)⁻¹ • x ∈ U :=
  Set.mem_smul_set_iff_inv_smul_mem

theorem pow_smul_mono (hU : U ⊆ γ • U) {k l : ℕ} (h : k ≤ l) : γ ^ k • U ⊆ γ ^ l • U := by
  induction l, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ l _ ih =>
    refine ih.trans ?_
    rw [pow_succ, mul_smul]
    exact Set.smul_set_mono hU

/-- The level `k` of the gap: `γ ^ k • W = γ ^ (k + 1) • U \ γ ^ k • U`. -/
theorem mem_level {k : ℕ} {x : X} : x ∈ γ ^ k • (γ • U \ U) ↔ x ∈ γ ^ (k + 1) • U ∧ x ∉ γ ^ k • U := by
  rw [Set.smul_set_sdiff, smul_smul, ← pow_succ, Set.mem_diff]

theorem level_unique (hU : U ⊆ γ • U) {k l : ℕ} {x : X} (hk : x ∈ γ ^ k • (γ • U \ U))
    (hl : x ∈ γ ^ l • (γ • U \ U)) : k = l := by
  rw [mem_level] at hk hl
  rcases lt_trichotomy k l with h | h | h
  · exact absurd (pow_smul_mono hU h hk.1) hl.2
  · exact h
  · exact absurd (pow_smul_mono hU h hl.1) hk.2

/-- The level `i ∈ ℤ` of the gap: `γ ^ i • W = γ ^ (i + 1) • U \ γ ^ i • U`. -/
theorem zpow_smul_gap (i : ℤ) : γ ^ i • (γ • U \ U) = γ ^ (i + 1) • U \ γ ^ i • U := by
  rw [Set.smul_set_sdiff, smul_smul, ← zpow_add_one]

/-- **The sets `γ ^ i • W`, `i ∈ ℤ`, are pairwise disjoint**, for a gap `W` of `γ`. -/
theorem zlevel_unique (hU : U ⊆ γ • U) {k l : ℤ} {x : X} (hk : x ∈ γ ^ k • (γ • U \ U)) (hl : x ∈ γ ^ l • (γ • U \ U)) : k = l := by
  -- a common power of `γ` makes both exponents nonnegative
  have key : ∀ i : ℤ, x ∈ γ ^ i • (γ • U \ U) → ∀ n : ℕ, 0 ≤ (n : ℤ) + i →
      γ ^ n • x ∈ γ ^ ((n : ℤ) + i).toNat • (γ • U \ U) := by
    intro i hi n hn
    have h1 : γ ^ ((n : ℤ) + i).toNat = γ ^ n * γ ^ i := by
      rw [← zpow_natCast γ ((n : ℤ) + i).toNat, Int.toNat_of_nonneg hn, zpow_add, zpow_natCast]
    rw [h1, mul_smul]
    exact Set.smul_mem_smul_set hi
  have h1 := key k hk (k.natAbs + l.natAbs) (by omega)
  have h2 := key l hl (k.natAbs + l.natAbs) (by omega)
  have h3 := level_unique hU h1 h2
  omega

/-- A gap is disjoint from its first translate, so it is not the whole space. -/
theorem IsGap.ne_univ [Nonempty X] {W : Set X} (h : IsGap γ W) : W ≠ Set.univ := by
  obtain ⟨U, _, hU, rfl⟩ := h
  intro h1
  obtain ⟨x⟩ := ‹Nonempty X›
  have h2 : x ∈ γ ^ 0 • (γ • U \ U) := by rw [h1]; simp
  have h3 : x ∈ γ ^ 1 • (γ • U \ U) := by rw [h1]; simp
  exact absurd (level_unique hU h2 h3) (by norm_num)

end Levels

/-- **`c ≥ 2`** (Section 13.1). -/
theorem two_le_of_coveredBy [Nonempty X] {k : ℕ} (h : CoveredBy Γ X k) : 2 ≤ k := by
  obtain ⟨γ, W, g, hW, hg⟩ := h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases k with _ | _ | k
  · obtain ⟨i, _⟩ := hg x₀
    exact i.elim0
  · exfalso
    haveI : Nonempty X := ⟨x₀⟩
    refine hW.ne_univ (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨i, hi⟩ := hg (g 0 • x)
    rw [show i = 0 from Fin.ext (by omega)] at hi
    exact Set.smul_mem_smul_set_iff.1 hi
  · omega

theorem two_le_gapNumber [Nonempty X] : 2 ≤ gapNumber Γ X :=
  le_iInf₂ fun k hk => by exact_mod_cast two_le_of_coveredBy hk

/-! ### Lower bounds -/

section Lower

variable {ι J : Type*} {row : ι → J} {s : ι → Γ} {P : ι → Set X}

omit [TopologicalSpace X] in
/-- **Every copy needs at least two pieces**, if there are at least two copies. -/
theorem two_le_row [Finite ι] [Nonempty X] [Nontrivial J] (h : IsSolution Set.univ row s P)
    (hne : ∀ i, (P i).Nonempty) (j : J) : 2 ≤ Nat.card {i // row i = j} := by
  obtain ⟨y₀⟩ := ‹Nonempty X›
  obtain ⟨i, ⟨hi, _⟩, _⟩ := h.target j y₀ (Set.mem_univ _)
  obtain ⟨j', hj'⟩ := exists_ne j
  obtain ⟨i', ⟨hi', _⟩, _⟩ := h.target j' y₀ (Set.mem_univ _)
  by_contra hlt
  have h1 : ∀ i₂, row i₂ = j → i₂ = i := by
    intro i₂ h2
    have h3 : Subsingleton {i // row i = j} := by
      rw [← Finite.card_le_one_iff_subsingleton]
      omega
    exact congrArg Subtype.val (Subsingleton.elim (⟨i₂, h2⟩ : {i // row i = j}) ⟨i, hi⟩)
  obtain ⟨x, hx⟩ := hne i'
  -- the only piece of the row is the whole space
  have h2 : x ∈ P i := by
    obtain ⟨i₂, ⟨h3, h4⟩, _⟩ := h.target j (s i • x) (Set.mem_univ _)
    rw [h1 i₂ h3, inv_smul_smul] at h4
    exact h4
  have h3 := h.disjoint x _ _ hx h2
  rw [h3, hi] at hi'
  exact hj' hi'.symm

/-- **What two pieces leave is a gap** (Section 13.1). Let `P` and `P'` be disjoint, let `P'` be clopen, and let `X` be the disjoint
union of `P` and `γ • P'`. Then the complement of `P ∪ P'` is `γ • P' \ P'`, and it is a gap of `γ`. -/
theorem compl_union_eq_gap {γ : Γ} {P P' : Set X} (hP' : IsClopen P') (hd : Disjoint P P') (h : IsCompl P (γ • P')) :
    (P ∪ P')ᶜ = γ • P' \ P' ∧ IsGap γ (P ∪ P')ᶜ := by
  have h1 : Pᶜ = γ • P' := h.compl_eq
  have h2 : (P ∪ P')ᶜ = γ • P' \ P' := by rw [Set.compl_union, h1, Set.diff_eq]
  refine ⟨h2, P', hP', ?_, h2⟩
  rw [← h1]
  exact hd.symm.subset_compl_right

/-- If a copy is made from two pieces, all pieces of the other copies lie in a gap. -/
theorem exists_gap_of_two (h : IsSolution Set.univ row s P) (hP : ∀ i, IsClopen (P i)) {i₁ i₂ : ι}
    (h12 : i₁ ≠ i₂) (hr : row i₁ = row i₂) (honly : ∀ i, row i = row i₁ → i = i₁ ∨ i = i₂) :
    ∃ W : Set X, IsGap ((s i₁)⁻¹ * s i₂) W ∧ ∀ i, row i ≠ row i₁ → P i ⊆ W := by
  -- `X = P i₁ ⊔ γ • P i₂`
  have h1 : ((s i₁)⁻¹ * s i₂) • P i₂ = (P i₁)ᶜ := by
    ext x
    obtain ⟨i, ⟨h2, h3⟩, hu⟩ := h.target (row i₁) (s i₁ • x) (Set.mem_univ _)
    rw [Set.mem_smul_set_iff_inv_smul_mem, mul_inv_rev, inv_inv, mul_smul]
    constructor
    · intro h4 h5
      have h6 := hu i₁ ⟨rfl, by rwa [inv_smul_smul]⟩
      have h7 := hu i₂ ⟨hr.symm, h4⟩
      exact h12 (h6.trans h7.symm)
    · intro h4
      rcases honly i h2 with rfl | rfl
      · rw [inv_smul_smul] at h3
        exact absurd h3 h4
      · exact h3
  refine ⟨(P i₁ ∪ P i₂)ᶜ, (compl_union_eq_gap (hP i₂) ?_ (by rw [h1]; exact isCompl_compl)).2, fun i hi x hx hx' => ?_⟩
  · exact Set.disjoint_left.2 fun x h2 h3 => h12 (h.disjoint x _ _ h2 h3)
  · rcases hx' with h2 | h2
    · exact hi (by rw [h.disjoint x _ _ hx h2])
    · exact hi (by rw [h.disjoint x _ _ hx h2, hr])

/-- If one copy is made from two pieces, every other copy needs at least `c` pieces. -/
theorem gapNumber_le_row [Finite ι] (h : IsSolution Set.univ row s P) (hP : ∀ i, IsClopen (P i)) {j j' : J}
    (hj : Nat.card {i // row i = j} = 2) (hj' : j' ≠ j) :
    gapNumber Γ X ≤ Nat.card {i // row i = j'} := by
  obtain ⟨⟨i₁, h1⟩, ⟨i₂, h2⟩, h12, h3⟩ := Nat.card_eq_two_iff.1 hj
  have honly : ∀ i, row i = row i₁ → i = i₁ ∨ i = i₂ := by
    intro i hi
    have h4 : (⟨i, hi.trans h1⟩ : {i // row i = j}) ∈
        ({⟨i₁, h1⟩, ⟨i₂, h2⟩} : Set {i // row i = j}) := by rw [h3]; trivial
    rcases h4 with h4 | h4
    · exact Or.inl (congrArg Subtype.val h4)
    · exact Or.inr (congrArg Subtype.val h4)
  obtain ⟨W, hW, hsub⟩ := exists_gap_of_two h hP (fun e => h12 (Subtype.ext e)) (h1.trans h2.symm) honly
  let e := (Finite.equivFin {i // row i = j'}).symm
  refine gapNumber_le ⟨_, W, fun k => s (e k), hW, fun y => ?_⟩
  obtain ⟨i, ⟨h4, h5⟩, _⟩ := h.target j' y (Set.mem_univ _)
  refine ⟨e.symm ⟨i, h4⟩, ?_⟩
  change y ∈ s (e (e.symm ⟨i, h4⟩)) • W
  rw [Equiv.apply_symm_apply, Set.mem_smul_set_iff_inv_smul_mem]
  exact hsub i (by rw [h4, h1]; exact hj') h5

/-- **The lower bound (94).** A decomposition into `m ≥ 2` copies with nonempty clopen pieces has at least
`2 + c (m - 1)` pieces if one copy has only two of them. -/
theorem lower_two [Finite ι] [Fintype J] (h : IsSolution Set.univ row s P) (hP : ∀ i, IsClopen (P i)) {j : J}
    (hj : Nat.card {i // row i = j} = 2) :
    2 + ((Fintype.card J - 1 : ℕ) : ℕ∞) * gapNumber Γ X ≤ Nat.card ι := by
  classical
  rw [card_eq_sum_rows row, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, Nat.cast_add,
    Nat.cast_sum, Nat.cast_ofNat]
  refine add_le_add le_rfl ?_
  have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase j)
    (fun j' => ((Nat.card {i // row i = j'} : ℕ) : ℕ∞)) (gapNumber Γ X)
    fun j' hj' => gapNumber_le_row h hP hj (Finset.ne_of_mem_erase hj')
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, nsmul_eq_mul] at h1
  exact h1

/-- **The lower bound (94), otherwise**: at least `3 m` pieces. -/
theorem lower_three [Finite ι] [Nonempty X] [Fintype J] [Nontrivial J] (h : IsSolution Set.univ row s P)
    (hne : ∀ i, (P i).Nonempty) (hj : ∀ j, Nat.card {i // row i = j} ≠ 2) :
    3 * Fintype.card J ≤ Nat.card ι := by
  rw [card_eq_sum_rows row, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
  refine Finset.card_nsmul_le_sum _ _ _ fun j _ => ?_
  have h1 := two_le_row h hne j
  have h2 := hj j
  omega

end Lower

end Paper4
