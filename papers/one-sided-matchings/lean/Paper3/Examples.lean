import Paper3.ExamplesTables

/-!
# Paper 3, §§10.2–10.3: Corollary 10 (cubic first counts) and six distinct spectra

Formalizes:
- **§10.2 (`exists_first_mod3`, `corollary10_sufficient`, `corollary10`)**: existence of first
  positive counts `(a ≡ 1, b ≡ 2 mod 3)` in cubic Borel perfect spectra without invariant
  probability, their exact characterization `b ≤ 2a ∧ a ≤ 2b`, the comparison `(7, 5)` vs `(10, 5)`,
  and the four cases when `4` works ([Rev34, Theorem 13.17]).
- **§10.3 (`six_spectra_cubic_forest`)**: minimal cubic 4-colored Cantor forest with explicit
  spectra `(3ℕ₀, ⟨3, 7⟩, ⟨3, 8⟩, ⟨3, 4⟩, ⟨3, 5⟩, ⟨3, 4⟩ ∩ ⟨3, 5⟩)`, all 15 pairwise distinctness
  inequalities, and concrete witnesses at `4, 5, 8, 10`.
-/

noncomputable section
open Classical

namespace Paper3
namespace Examples

open Theorem1 Words

/-! ### 1. §10.2 Corollary 10 (cubic first counts `(a ≡ 1, b ≡ 2 mod 3)`) -/

/-- `a` is the least positive member of `S` congruent to `r (mod 3)`. -/
def IsFirstMod3 (S : Set ℕ) (r a : ℕ) : Prop :=
  a ∈ S ∧ 0 < a ∧ a % 3 = r ∧ ∀ x ∈ S, 0 < x → x % 3 = r → a ≤ x

/-- **§10.2 (existence of first counts)**: On any cubic bipartite Cantor graph with no invariant
probability on clopens, `B(G)` is cofinite and therefore has a least positive member `a ≡ 1` and
a least positive member `b ≡ 2 (mod 3)`. -/
theorem exists_first_mod3 {V I : Type*} [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] [Fintype I]
    (G : ColorGraph V I) (hreg : G.Regular 3) (hno : ¬ G.HasInvariantProb) :
    (∃ a, IsFirstMod3 G.borelPerfect 1 a) ∧ (∃ b, IsFirstMod3 G.borelPerfect 2 b) := by
  obtain ⟨hadm, hBeq⟩ := G.theorem1_necessary hreg (by omega) hno
  have hB_cofin : ((G.borelPerfect)ᶜ : Set ℕ).Finite := by
    rw [hBeq, Set.compl_inter]
    exact hadm.t0_cofin.union hadm.t1_cofin
  have hex : ∀ r ∈ ({1, 2} : Finset ℕ), ∃ a, IsFirstMod3 G.borelPerfect r a := fun r hr => by
    let N := hB_cofin.toFinset.sup id + 1
    have hmem : 3 * N + r ∈ G.borelPerfect := by
      by_contra hnot
      have hle : 3 * N + r ≤ hB_cofin.toFinset.sup id :=
        Finset.le_sup (f := id) (hB_cofin.mem_toFinset.mpr hnot)
      omega
    have hr12 : r = 1 ∨ r = 2 := by simpa using hr
    have hex' : ∃ x, x ∈ G.borelPerfect ∧ 0 < x ∧ x % 3 = r :=
      ⟨3 * N + r, hmem, by omega, by omega⟩
    let a := Nat.find hex'
    have ha := Nat.find_spec hex'
    exact ⟨a, ha.1, ha.2.1, ha.2.2, fun x hx hpos hmod => Nat.find_min' hex' ⟨hx, hpos, hmod⟩⟩
  exact ⟨hex 1 (by simp), hex 2 (by simp)⟩

/-- Cubic numerical semigroup `3ℕ₀ ∪ (a + 3ℕ₀) ∪ (b + 3ℕ₀)` when `a ≡ 1, b ≡ 2 (mod 3)`
and `b ≤ 2a ∧ a ≤ 2b` (§10.2). -/
def cubicPairMonoid {a b : ℕ} (ha : a % 3 = 1) (hb : b % 3 = 2)
    (hba : b ≤ 2 * a) (hab : a ≤ 2 * b) : AddSubmonoid ℕ where
  carrier := {k | 3 ∣ k ∨ (k % 3 = 1 ∧ a ≤ k) ∨ (k % 3 = 2 ∧ b ≤ k)}
  zero_mem' := Or.inl (dvd_zero 3)
  add_mem' := by
    intro x y hx hy
    rcases hx with hx0 | ⟨hx1, hxa⟩ | ⟨hx2, hxb⟩ <;>
    rcases hy with hy0 | ⟨hy1, hya⟩ | ⟨hy2, hyb⟩
    · exact Or.inl (dvd_add hx0 hy0)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- **Corollary 10 (sufficiency, §10.2)**: Every pair `(a, b)` with `a ≡ 1`, `b ≡ 2 (mod 3)` and
`b ≤ 2a ∧ a ≤ 2b` occurs on a minimal cubic 4-colored Cantor forest with no invariant probability
and `B(G) = cubicPairMonoid ha hb hba hab`. -/
theorem corollary10_sufficient {a b : ℕ}
    (ha : a % 3 = 1) (hb : b % 3 = 2) (hba : b ≤ 2 * a) (hab : a ≤ 2 * b) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.borelPerfect = (cubicPairMonoid ha hb hba hab : Set ℕ) ∧
      IsFirstMod3 G.borelPerfect 1 a ∧ IsFirstMod3 G.borelPerfect 2 b := by
  let S := cubicPairMonoid ha hb hba hab
  have hScof : IsNumericalSemigroup S := by
    refine (Finset.finite_toSet (Finset.range (max a b))).subset fun k hk => ?_
    simp only [Set.mem_compl_iff, SetLike.mem_coe, S, cubicPairMonoid, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_or, not_and, not_le] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact (hk.1 (Nat.dvd_of_mod_eq_zero h0)).elim
    · exact lt_of_lt_of_le (hk.2.1 h1) (le_max_left a b)
    · exact lt_of_lt_of_le (hk.2.2 h2) (le_max_right a b)
  have h3S : 3 ∈ S := Or.inl (dvd_refl 3)
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, _, _, _, _, _, hBP, _, _, _⟩ :=
    theorem1_sufficient (d := 3) (by omega) (admissibleFive_same_S hScof h3S le_rfl)
  have hBP' : G.borelPerfect = (S : Set ℕ) := by simpa using hBP
  refine ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo, hBP', ?_, ?_⟩
  · rw [hBP']
    refine ⟨Or.inr (Or.inl ⟨ha, le_rfl⟩), by omega, ha, fun x hx _ hx1 => ?_⟩
    rcases hx with hx0 | ⟨_, hxa⟩ | ⟨hx2, _⟩
    · omega
    · exact hxa
    · omega
  · rw [hBP']
    refine ⟨Or.inr (Or.inr ⟨hb, le_rfl⟩), by omega, hb, fun x hx _ hx2 => ?_⟩
    rcases hx with hx0 | ⟨hx1, _⟩ | ⟨_, hxb⟩
    · omega
    · omega
    · exact hxb

/-- **Corollary 10 (Paper 3, §10.2)**: For `a ≡ 1 (mod 3)` and `b ≡ 2 (mod 3)`, the pair `(a, b)`
occurs as the first positive Borel perfect counts in the two nonzero residues mod 3 on a cubic
bipartite Cantor graph with no invariant probability **iff** `b ≤ 2a ∧ a ≤ 2b`. Necessity holds
for every finite-color cubic Cantor graph; sufficiency (`corollary10_sufficient`) yields a
minimal cubic 4-colored Cantor forest. -/
theorem corollary10 {a b : ℕ}
    (ha : a % 3 = 1) (hb : b % 3 = 2) :
    (∃ (V I : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
       (_ : Fintype I) (G : ColorGraph V I),
       IsCantor V ∧ G.Regular 3 ∧ ¬ G.HasInvariantProb ∧
       IsFirstMod3 G.borelPerfect 1 a ∧ IsFirstMod3 G.borelPerfect 2 b) ↔
    (b ≤ 2 * a ∧ a ≤ 2 * b) := by
  constructor
  · rintro ⟨V, I, _, _, _, _, G, _, _, _, haF, hbF⟩
    have h2a : 2 * a ∈ G.borelPerfect := by
      have h1 : a + a ∈ G.borelPerfect := G.borelPerfectMonoid.add_mem haF.1 haF.1
      simpa [two_mul] using h1
    have h2b : 2 * b ∈ G.borelPerfect := by
      have h1 : b + b ∈ G.borelPerfect := G.borelPerfectMonoid.add_mem hbF.1 hbF.1
      simpa [two_mul] using h1
    exact ⟨hbF.2.2.2 (2 * a) h2a (by omega) (by omega),
           haF.2.2.2 (2 * b) h2b (by omega) (by omega)⟩
  · rintro ⟨hba, hab⟩
    obtain ⟨V, _, _, _, G, hC, _, hR, _, hNo, _, haF, hbF⟩ :=
      corollary10_sufficient ha hb hba hab
    exact ⟨V, Fin 4, inferInstance, inferInstance, inferInstance, inferInstance, G,
      hC, hR, hNo, haF, hbF⟩

/-- **§10.2**: `(7, 5)` and `(10, 5)` both satisfy `b ≤ 2a ∧ a ≤ 2b`, agree on every count `≤ 6`,
and differ at `7`! -/
theorem cubic_seven_five_vs_ten_five :
    let S75 := cubicPairMonoid (a := 7) (b := 5) (by decide) (by decide) (by omega) (by omega)
    let S105 := cubicPairMonoid (a := 10) (b := 5) (by decide) (by decide) (by omega) (by omega)
    (∀ k ≤ 6, k ∈ S75 ↔ k ∈ S105) ∧ 7 ∈ S75 ∧ 7 ∉ S105 := by
  refine ⟨fun k hk => ?_, Or.inr (Or.inl ⟨by decide, le_rfl⟩), by simp [cubicPairMonoid]⟩
  simp only [cubicPairMonoid, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  omega

/-- **§10.2 / [Rev34, Theorem 13.17]**: When `3 ∈ S` and `4 ∈ S` for an additive submonoid `S`,
every `k ≥ 6` lies in `S`, and `S` is one of the four lists determined by `1, 2, 5`. -/
theorem cubic_four_works_cases {S : AddSubmonoid ℕ} (h3 : 3 ∈ S) (h4 : 4 ∈ S) :
    (∀ k ≥ 6, k ∈ S) ∧
    (S = ⊤ ∨
     S = threshMonoid 2 ∨
     (S : Set ℕ) = {k | k = 0 ∨ k = 3 ∨ 4 ≤ k} ∨
     (S : Set ℕ) = {k | k = 0 ∨ k = 3 ∨ k = 4 ∨ 6 ≤ k}) := by
  have hge6 : ∀ k ≥ 6, k ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases h6 : k = 6
      · subst h6; simpa using S.add_mem h3 h3
      · by_cases h7 : k = 7
        · subst h7; simpa using S.add_mem h3 h4
        · by_cases h8 : k = 8
          · subst h8; simpa using S.add_mem h4 h4
          · have h1 := ih (k - 3) (by omega) (by omega)
            have hEq : (k - 3) + 3 = k := by omega
            rw [← hEq]; exact S.add_mem h1 h3
  refine ⟨hge6, ?_⟩
  by_cases h1 : 1 ∈ S
  · left; ext k; simp only [AddSubmonoid.mem_top, iff_true]
    simpa [smul_eq_mul] using S.nsmul_mem h1 k
  · by_cases h2 : 2 ∈ S
    · right; left; ext k; simp only [mem_threshMonoid]
      constructor
      · intro hk
        by_cases hk0 : k = 0; · exact Or.inl hk0
        by_cases hk1 : k = 1; · subst hk1; exact (h1 hk).elim
        exact Or.inr (by omega)
      · rintro (rfl | hk2)
        · exact S.zero_mem
        · by_cases hlt : k < 6
          · have hc : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
            rcases hc with rfl | rfl | rfl | rfl
            · exact h2
            · exact h3
            · exact h4
            · simpa using S.add_mem h2 h3
          · exact hge6 k (by omega)
    · by_cases h5 : 5 ∈ S
      · right; right; left; ext k; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
        constructor
        · intro hk
          by_cases hk0 : k = 0; · exact Or.inl hk0
          by_cases hk1 : k = 1; · subst hk1; exact (h1 hk).elim
          by_cases hk2 : k = 2; · subst hk2; exact (h2 hk).elim
          by_cases hk3 : k = 3; · exact Or.inr (Or.inl hk3)
          exact Or.inr (Or.inr (by omega))
        · rintro (rfl | rfl | hk4)
          · exact S.zero_mem
          · exact h3
          · by_cases h4' : k = 4; · subst h4'; exact h4
            by_cases h5' : k = 5; · subst h5'; exact h5
            exact hge6 k (by omega)
      · right; right; right; ext k; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
        constructor
        · intro hk
          by_cases hk0 : k = 0; · exact Or.inl hk0
          by_cases hk1 : k = 1; · subst hk1; exact (h1 hk).elim
          by_cases hk2 : k = 2; · subst hk2; exact (h2 hk).elim
          by_cases hk3 : k = 3; · exact Or.inr (Or.inl hk3)
          by_cases hk4 : k = 4; · exact Or.inr (Or.inr (Or.inl hk4))
          by_cases hk5 : k = 5; · subst hk5; exact (h5 hk).elim
          exact Or.inr (Or.inr (Or.inr (by omega)))
        · rintro (rfl | rfl | rfl | hk6)
          · exact S.zero_mem
          · exact h3
          · exact h4
          · exact hge6 k hk6

/-! ### 6. §10.3 Six different answers on one cubic forest -/

/-- Two-generator additive submonoid `⟨3, b⟩ = {3x + by | x, y : ℕ}` (for `b = 4, 5, 7, 8`). -/
def gen3 (b : ℕ) : AddSubmonoid ℕ where
  carrier := {n | ∃ x y : ℕ, 3 * x + b * y = n}
  zero_mem' := ⟨0, 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    exact ⟨x₁ + x₂, y₁ + y₂, by ring⟩

@[simp] theorem mem_gen3 {b n : ℕ} : n ∈ gen3 b ↔ ∃ x y : ℕ, 3 * x + b * y = n := Iff.rfl

private theorem isNumericalSemigroup_gen3 {b : ℕ} (hb : b % 3 ≠ 0) :
    IsNumericalSemigroup (gen3 b) := by
  refine (Finset.finite_toSet (Finset.range (2 * b))).subset fun n hn => ?_
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_gen3, not_exists] at hn
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  push Not at hge
  have hcases : (n % 3 = 0) ∨ (n % 3 = b % 3) ∨ (n % 3 = (2 * b) % 3) := by omega
  rcases hcases with h0 | h1 | h2
  · exact hn (n / 3) 0 (by omega)
  · exact hn ((n - b) / 3) 1 (by omega)
  · exact hn ((n - 2 * b) / 3) 2 (by omega)

theorem six_spectra_admissible :
    AdmissibleFive 3 (mulMonoid 3) (gen3 7) (gen3 8) (gen3 4) (gen3 5) where
  u0_cofin := isNumericalSemigroup_gen3 (by decide)
  u1_cofin := isNumericalSemigroup_gen3 (by decide)
  t0_cofin := isNumericalSemigroup_gen3 (by decide)
  t1_cofin := isNumericalSemigroup_gen3 (by decide)
  d_mem := dvd_refl 3
  m_le_u0 := by rintro _ ⟨q, rfl⟩; exact ⟨q, 0, by ring⟩
  m_le_u1 := by rintro _ ⟨q, rfl⟩; exact ⟨q, 0, by ring⟩
  u0_le_t0 := fun _ ⟨x, y, h⟩ => ⟨x + y, y, by omega⟩
  u1_le_t1 := fun _ ⟨x, y, h⟩ => ⟨x + y, y, by omega⟩
  comp_u0 := fun _ ⟨x, y, h⟩ => ⟨2 * x + 2 * y, y, by omega⟩
  comp_u1 := fun _ ⟨x, y, h⟩ => ⟨2 * x + 3 * y, y, by omega⟩
  comp_t0 := fun _ ⟨x, y, h⟩ => ⟨2 * x + y, y, by omega⟩
  comp_t1 := fun _ ⟨x, y, h⟩ => ⟨2 * x + 2 * y, y, by omega⟩

/-- **§10.3**: A minimal cubic 4-colored Cantor forest with no invariant probability having
explicit spectra `C = 3ℕ₀`, `C₀ = ⟨3, 7⟩`, `C₁ = ⟨3, 8⟩`, `B₀ = ⟨3, 4⟩`, `B₁ = ⟨3, 5⟩`,
`B = ⟨3, 4⟩ ∩ ⟨3, 5⟩`, ALL SIX pairwise distinct (15 inequalities), with explicit copy witnesses
at `4, 5, 8, 10`! -/
theorem six_spectra_cubic_forest :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      -- Exact explicit spectra:
      G.clopenPerfect = (mulMonoid 3 : Set ℕ) ∧
      G.clopenSide false = (gen3 7 : Set ℕ) ∧
      G.clopenSide true = (gen3 8 : Set ℕ) ∧
      G.borelSide false = (gen3 4 : Set ℕ) ∧
      G.borelSide true = (gen3 5 : Set ℕ) ∧
      G.borelPerfect = (gen3 4 : Set ℕ) ∩ (gen3 5 : Set ℕ) ∧
      -- All 6 spectra are pairwise distinct (15 inequalities):
      G.clopenPerfect ≠ G.clopenSide false ∧
      G.clopenPerfect ≠ G.clopenSide true ∧
      G.clopenPerfect ≠ G.borelSide false ∧
      G.clopenPerfect ≠ G.borelSide true ∧
      G.clopenPerfect ≠ G.borelPerfect ∧
      G.clopenSide false ≠ G.clopenSide true ∧
      G.clopenSide false ≠ G.borelSide false ∧
      G.clopenSide false ≠ G.borelSide true ∧
      G.clopenSide false ≠ G.borelPerfect ∧
      G.clopenSide true ≠ G.borelSide false ∧
      G.clopenSide true ≠ G.borelSide true ∧
      G.clopenSide true ≠ G.borelPerfect ∧
      G.borelSide false ≠ G.borelSide true ∧
      G.borelSide false ≠ G.borelPerfect ∧
      G.borelSide true ≠ G.borelPerfect ∧
      -- Concrete §10.3 witnesses:
      (4 ∈ G.borelSide false ∧ 4 ∉ G.borelSide true) ∧
      (5 ∈ G.borelSide true ∧ 5 ∉ G.borelSide false) ∧
      (8 ∈ G.borelPerfect ∧ 8 ∈ G.clopenSide true ∧ 8 ∉ G.clopenSide false) ∧
      (10 ∈ G.borelPerfect ∧ 10 ∈ G.clopenSide false ∧ 10 ∉ G.clopenSide true) := by
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _⟩ :=
    theorem1_sufficient (d := 3) (by omega) six_spectra_admissible
  -- Membership helpers for 4, 5, 7, 8, 10:
  have h4_T0 : 4 ∈ gen3 4 := ⟨0, 1, rfl⟩
  have h4_not_T1 : 4 ∉ gen3 5 := by rintro ⟨x, y, h⟩; omega
  have h4_not_U0 : 4 ∉ gen3 7 := by rintro ⟨x, y, h⟩; omega
  have h5_T1 : 5 ∈ gen3 5 := ⟨0, 1, rfl⟩
  have h5_not_T0 : 5 ∉ gen3 4 := by rintro ⟨x, y, h⟩; omega
  have h5_not_U1 : 5 ∉ gen3 8 := by rintro ⟨x, y, h⟩; omega
  have h7_U0 : 7 ∈ gen3 7 := ⟨0, 1, rfl⟩
  have h7_not_M : 7 ∉ mulMonoid 3 := by intro h; rcases h with ⟨q, hq⟩; omega
  have h7_not_U1 : 7 ∉ gen3 8 := by rintro ⟨x, y, h⟩; omega
  have h7_not_T1 : 7 ∉ gen3 5 := by rintro ⟨x, y, h⟩; omega
  have h8_U1 : 8 ∈ gen3 8 := ⟨0, 1, rfl⟩
  have h8_T0 : 8 ∈ gen3 4 := ⟨0, 2, rfl⟩
  have h8_T1 : 8 ∈ gen3 5 := ⟨1, 1, rfl⟩
  have h8_not_M : 8 ∉ mulMonoid 3 := by intro h; rcases h with ⟨q, hq⟩; omega
  have h8_not_U0 : 8 ∉ gen3 7 := by rintro ⟨x, y, h⟩; omega
  have h10_U0 : 10 ∈ gen3 7 := ⟨1, 1, rfl⟩
  have h10_T0 : 10 ∈ gen3 4 := ⟨2, 1, rfl⟩
  have h10_T1 : 10 ∈ gen3 5 := ⟨0, 2, rfl⟩
  have h10_not_U1 : 10 ∉ gen3 8 := by rintro ⟨x, y, h⟩; omega
  refine ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo,
    hCP, hCS0, hCS1, hBS0, hBS1, hBP,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨by rw [hBS0]; exact h4_T0, fun h => h4_not_T1 (by rw [hBS1] at h; exact h)⟩,
    ⟨by rw [hBS1]; exact h5_T1, fun h => h5_not_T0 (by rw [hBS0] at h; exact h)⟩,
    ⟨by rw [hBP]; exact ⟨h8_T0, h8_T1⟩, by rw [hCS1]; exact h8_U1, fun h => h8_not_U0 (by rw [hCS0] at h; exact h)⟩,
    ⟨by rw [hBP]; exact ⟨h10_T0, h10_T1⟩, by rw [hCS0]; exact h10_U0, fun h => h10_not_U1 (by rw [hCS1] at h; exact h)⟩⟩
  · intro h; apply h7_not_M; change 7 ∈ (mulMonoid 3 : Set ℕ); rw [← hCP, h, hCS0]; exact h7_U0
  · intro h; apply h8_not_M; change 8 ∈ (mulMonoid 3 : Set ℕ); rw [← hCP, h, hCS1]; exact h8_U1
  · intro h; apply h7_not_M; change 7 ∈ (mulMonoid 3 : Set ℕ); rw [← hCP, h, hBS0]; exact six_spectra_admissible.u0_le_t0 h7_U0
  · intro h; apply h8_not_M; change 8 ∈ (mulMonoid 3 : Set ℕ); rw [← hCP, h, hBS1]; exact h8_T1
  · intro h; apply h8_not_M; change 8 ∈ (mulMonoid 3 : Set ℕ); rw [← hCP, h, hBP]; exact ⟨h8_T0, h8_T1⟩
  · intro h; apply h7_not_U1; change 7 ∈ (gen3 8 : Set ℕ); rw [← hCS1, ← h, hCS0]; exact h7_U0
  · intro h; apply h4_not_U0; change 4 ∈ (gen3 7 : Set ℕ); rw [← hCS0, h, hBS0]; exact h4_T0
  · intro h; apply h7_not_T1; change 7 ∈ (gen3 5 : Set ℕ); rw [← hBS1, ← h, hCS0]; exact h7_U0
  · intro h; apply h7_not_T1
    have h7 : 7 ∈ (gen3 4 : Set ℕ) ∩ (gen3 5 : Set ℕ) := by rw [← hBP, ← h, hCS0]; exact h7_U0
    exact h7.2
  · intro h; apply h4_not_T1; apply six_spectra_admissible.u1_le_t1
    change 4 ∈ (gen3 8 : Set ℕ); rw [← hCS1, h, hBS0]; exact h4_T0
  · intro h; apply h5_not_U1; change 5 ∈ (gen3 8 : Set ℕ); rw [← hCS1, h, hBS1]; exact h5_T1
  · intro h; apply h10_not_U1; change 10 ∈ (gen3 8 : Set ℕ); rw [← hCS1, h, hBP]; exact ⟨h10_T0, h10_T1⟩
  · intro h; apply h4_not_T1; change 4 ∈ (gen3 5 : Set ℕ); rw [← hBS1, ← h, hBS0]; exact h4_T0
  · intro h; apply h4_not_T1
    have h4 : 4 ∈ (gen3 4 : Set ℕ) ∩ (gen3 5 : Set ℕ) := by rw [← hBP, ← h, hBS0]; exact h4_T0
    exact h4.2
  · intro h; apply h5_not_T0
    have h5 : 5 ∈ (gen3 4 : Set ℕ) ∩ (gen3 5 : Set ℕ) := by rw [← hBP, ← h, hBS1]; exact h5_T1
    exact h5.1

end Examples
end Paper3
