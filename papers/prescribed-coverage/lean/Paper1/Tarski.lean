import Paper1.Decomposition
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Paper 1: the clopen Tarski alternative (Section 8.2)

`theorem81` is Theorem 8.1. `corollary82_nonamenable` and `corollary82_amenable` are the two halves of
Corollary 8.2. The group need not be countable.
-/

namespace Paper1

open Topology
open scoped Pointwise

/-! ### Finitely additive probabilities -/

/-- **A finitely additive probability** on an algebra `𝒜` of subsets of `X` (Section 8.2). Only the
values on the sets in `𝒜` matter. -/
structure IsFinAddProb {X : Type*} (𝒜 : Set (Set X)) (μ : Set X → ℝ) : Prop where
  nonneg : ∀ E ∈ 𝒜, 0 ≤ μ E
  univ : μ Set.univ = 1
  add : ∀ E ∈ 𝒜, ∀ F ∈ 𝒜, Disjoint E F → μ (E ∪ F) = μ E + μ F

/-- There is an invariant finitely additive probability on the algebra `𝒜`. -/
def HasInvariantProb (Γ : Type*) {X : Type*} [Group Γ] [MulAction Γ X] (𝒜 : Set (Set X)) : Prop :=
  ∃ μ, IsFinAddProb 𝒜 μ ∧ ∀ g : Γ, ∀ E ∈ 𝒜, μ ((fun x => g • x) '' E) = μ E

/-- **An amenable group** (Section 8.2): the left action on itself has an invariant finitely additive
probability on all subsets. -/
def IsAmenable (Γ : Type*) [Group Γ] : Prop := HasInvariantProb Γ (Set.univ : Set (Set Γ))

/-- **A free action** (Section 8.2). -/
def IsFreeAction (Γ X : Type*) [Group Γ] [MulAction Γ X] : Prop :=
  ∀ (g : Γ) (x : X), g • x = x → g = 1

/-- Free actions are the actions in Mathlib's class `IsCancelSMul`. -/
theorem isFreeAction_iff {Γ X : Type*} [Group Γ] [MulAction Γ X] : IsFreeAction Γ X ↔ IsCancelSMul Γ X :=
  isCancelSMul_iff_eq_one_of_smul_eq.symm

/-- Finite additivity for finitely many disjoint sets. -/
theorem IsFinAddProb.sum {X κ : Type*} {𝒜 : Set (Set X)} {μ : Set X → ℝ} (hμ : IsFinAddProb 𝒜 μ)
    (h0 : ∅ ∈ 𝒜) (hU : ∀ E ∈ 𝒜, ∀ F ∈ 𝒜, E ∪ F ∈ 𝒜) {E : κ → Set X} (t : Finset κ)
    (hE : ∀ i ∈ t, E i ∈ 𝒜) (hd : ∀ i ∈ t, ∀ j ∈ t, ∀ x, x ∈ E i → x ∈ E j → i = j) :
    (⋃ i ∈ t, E i) ∈ 𝒜 ∧ μ (⋃ i ∈ t, E i) = ∑ i ∈ t, μ (E i) := by
  classical
  have hμ0 : μ ∅ = 0 := by
    have h := hμ.add ∅ h0 ∅ h0 (Set.disjoint_empty _)
    rw [Set.union_empty] at h
    linarith
  induction t using Finset.induction_on with
  | empty => simp [h0, hμ0]
  | insert i t hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hE j (Finset.mem_insert_of_mem hj)) fun j hj k hk =>
      hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have h4 : Disjoint (E i) (⋃ j ∈ t, E j) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx'
      have h5 := hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) x hx hxj
      exact hi (h5 ▸ hj)
    have hEi := hE i (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ← h2]
    exact ⟨hU _ hEi _ h1, hμ.add _ hEi _ h1 h4⟩

variable {Γ X J : Type*} [Group Γ] [MulAction Γ X]

/-- **The mass computation.** A decomposition into at least two copies, with pieces in an invariant
algebra, rules out an invariant probability on that algebra. -/
theorem IsDecomposition.not_hasInvariantProb [Fintype J] {S : Finset Γ} {P : Γ → J → Set X}
    (hD : IsDecomposition S P) (hJ : 2 ≤ Fintype.card J) {𝒜 : Set (Set X)} (h0 : ∅ ∈ 𝒜)
    (hU : ∀ E ∈ 𝒜, ∀ F ∈ 𝒜, E ∪ F ∈ 𝒜) (hg : ∀ g : Γ, ∀ E ∈ 𝒜, (fun x => g • x) '' E ∈ 𝒜)
    (hP : ∀ s j, P s j ∈ 𝒜) : ¬HasInvariantProb Γ 𝒜 := by
  rintro ⟨μ, hμ, hinv⟩
  have h1 : ∑ p ∈ S ×ˢ (Finset.univ : Finset J), μ (P p.1 p.2) = 1 := by
    have h := hμ.sum h0 hU (E := fun p : Γ × J => P p.1 p.2) (S ×ˢ Finset.univ)
      (fun p _ => hP _ _) fun p hp q hq x hx hx' =>
        (hD.source x).unique ⟨(Finset.mem_product.1 hp).1, hx⟩ ⟨(Finset.mem_product.1 hq).1, hx'⟩
    have h2 : ⋃ p ∈ S ×ˢ (Finset.univ : Finset J), P p.1 p.2 = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨p, ⟨hp, hx⟩, _⟩ := hD.source x
      exact Set.mem_iUnion₂.2 ⟨p, Finset.mem_product.2 ⟨hp, Finset.mem_univ _⟩, hx⟩
    rw [h2, hμ.univ] at h
    exact h.2.symm
  have h2 : ∀ j, ∑ s ∈ S, μ (P s j) = 1 := by
    intro j
    have h := hμ.sum h0 hU (E := fun s => (fun x => s • x) '' P s j) S
      (fun s _ => hg s _ (hP s j)) fun s hs t ht x hx hx' =>
        (hD.target j x).unique ⟨hs, hx⟩ ⟨ht, hx'⟩
    have h3 : ⋃ s ∈ S, (fun x => s • x) '' P s j = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨s, ⟨hs, hx⟩, _⟩ := hD.target j x
      exact Set.mem_iUnion₂.2 ⟨s, hs, hx⟩
    rw [h3, hμ.univ] at h
    rw [h.2]
    exact Finset.sum_congr rfl fun s _ => (hinv s _ (hP s j)).symm
  rw [Finset.sum_product_right] at h1
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  have h3 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  linarith

/-! ### Expansion -/

/-- Moving a set by `g` changes its number of points in `F` by at most the number of points of `g • F` outside
`F`. Here `A` consists of the points of `F` in `g • E`, and `B` of those in `E`. -/
theorem card_move [DecidableEq X] (g : Γ) {F A B : Finset X} {E : Set X}
    (hA : ∀ x, x ∈ A ↔ x ∈ F ∧ x ∈ (fun x => g • x) '' E) (hB : ∀ x, x ∈ B ↔ x ∈ F ∧ x ∈ E) :
    A.card ≤ B.card + ((F.image fun x => g • x) \ F).card ∧
      B.card ≤ A.card + ((F.image fun x => g • x) \ F).card := by
  have hinj : Function.Injective fun x : X => g • x := MulAction.injective g
  have hBc : (B.image fun x => g • x).card = B.card := Finset.card_image_of_injective _ hinj
  have hFc : (F \ F.image fun x => g • x).card = ((F.image fun x => g • x) \ F).card :=
    Finset.card_sdiff_comm (Finset.card_image_of_injective _ hinj).symm
  constructor
  · -- a point of `A` in `g • F` comes from `B`
    rw [← hBc, ← hFc]
    refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hyF, z, hz, rfl⟩ := (hA y).1 hy
    by_cases h : g • z ∈ F.image fun x => g • x
    · obtain ⟨x, hx, hxz⟩ := Finset.mem_image.1 h
      refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((hB z).2 ⟨?_, hz⟩))
      rwa [← hinj hxz]
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hyF, h⟩)
  · -- `g` sends a point of `B` into `A` or out of `F`
    rw [← hBc]
    refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hxF, hxE⟩ := (hB x).1 hx
    by_cases h : g • x ∈ F
    · exact Finset.mem_union_left _ ((hA _).2 ⟨h, x, hxE, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hxF, h⟩)

/-- **The sets `F_{K,n}`** in the proofs of Theorem 8.1 and Corollary 8.3. If the finite sets do not expand, there
are nonempty finite sets `F i`, one for each pair `i` of a finite set `K` of moves and a number `n`, such that each
`g ∈ K` moves fewer than `|F i| / (n + 1)` points of `F i` out of `F i`. The ultrafilter contains all the sets of
pairs `{(K', n') | K ⊆ K', n ≤ n'}`, so along it the share of these points tends to zero for every `g`. -/
theorem exists_almost_invariant [DecidableEq X]
    (h : ¬∃ (S : Finset Γ) (ε : ℝ), 0 < ε ∧
      ∀ F : Finset X, (1 + ε) * (F.card : ℝ) ≤ (S • F).card) :
    ∃ (𝒰 : Ultrafilter (Finset Γ × ℕ)) (F : Finset Γ × ℕ → Finset X),
      (∀ i, 0 < ((F i).card : ℝ)) ∧
      (∀ i, ∀ g ∈ i.1, (((F i).image fun x => g • x) \ F i).card < ((F i).card : ℝ) / (i.2 + 1)) ∧
      ∀ g : Γ, Filter.Tendsto
        (fun i => ((((F i).image fun x => g • x) \ F i).card : ℝ) / (F i).card) 𝒰 (𝓝 0) := by
  classical
  have h1 : ∀ i : Finset Γ × ℕ, ∃ F : Finset X,
      ((insert 1 i.1 • F).card : ℝ) < (1 + 1 / ((i.2 : ℝ) + 1)) * F.card := by
    intro i
    by_contra h2
    exact h ⟨insert 1 i.1, 1 / ((i.2 : ℝ) + 1), by positivity, fun F =>
      not_lt.1 fun h3 => h2 ⟨F, h3⟩⟩
  choose F hF using h1
  have hF0 : ∀ i, 0 < ((F i).card : ℝ) := by
    intro i
    rcases (F i).eq_empty_or_nonempty with h2 | h2
    · have h3 := hF i
      rw [h2] at h3
      simp at h3
    · exact_mod_cast h2.card_pos
  -- both `F` and `g • F` lie in `K • F`
  have hmove : ∀ i, ∀ g ∈ i.1,
      (((F i).image fun x => g • x) \ F i).card < ((F i).card : ℝ) / (i.2 + 1) := by
    intro i g hg
    have h2 : (((F i).image fun x => g • x) \ F i).card + (F i).card ≤
        (insert 1 i.1 • F i).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint]
      refine Finset.card_le_card (Finset.union_subset (Finset.sdiff_subset.trans ?_) ?_)
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.smul_mem_smul (Finset.mem_insert_of_mem hg) hx
      · intro x hx
        have h3 := Finset.smul_mem_smul (Finset.mem_insert_self (1 : Γ) i.1) hx
        rwa [one_smul] at h3
    have h2' : ((((F i).image fun x => g • x) \ F i).card : ℝ) + (F i).card ≤
        (insert 1 i.1 • F i).card := by exact_mod_cast h2
    have h3 := hF i
    rw [add_mul, one_mul, one_div_mul_eq_div] at h3
    linarith
  let 𝒰 : Ultrafilter (Finset Γ × ℕ) := Ultrafilter.of Filter.atTop
  have h𝒰 : (𝒰 : Filter (Finset Γ × ℕ)) ≤ Filter.atTop := Ultrafilter.of_le _
  refine ⟨𝒰, F, hF0, hmove, fun g => ?_⟩
  refine squeeze_zero' (g := fun i : Finset Γ × ℕ => 1 / ((i.2 : ℝ) + 1))
    (Filter.Eventually.of_forall fun i => by positivity) ?_ ?_
  · filter_upwards [h𝒰 (Filter.eventually_ge_atTop (({g}, 0) : Finset Γ × ℕ))] with i hi
    have h2 := (hmove i g (hi.1 (Finset.mem_singleton_self g))).le
    rwa [div_le_iff₀ (hF0 i), one_div_mul_eq_div]
  · refine Filter.Tendsto.mono_left ?_ h𝒰
    rw [← Filter.prod_atTop_atTop_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp Filter.tendsto_snd

/-- **The first step from 1 to 4 in Theorem 8.1.** If there is no invariant finitely additive
probability on all subsets, then the finite sets expand under a finite set of moves. Otherwise a limit
of the uniform probabilities on the sets `F_{K,n}` would be invariant. -/
theorem exists_expansion [DecidableEq X] (h : ¬HasInvariantProb Γ (Set.univ : Set (Set X))) :
    ∃ (S : Finset Γ) (ε : ℝ), 0 < ε ∧ ∀ F : Finset X, (1 + ε) * (F.card : ℝ) ≤ (S • F).card := by
  classical
  by_contra hcon
  obtain ⟨𝒰, F, hF0, _, hF⟩ := exists_almost_invariant hcon
  -- the uniform probabilities, and their limits along the ultrafilter
  let A : Set X → Finset Γ × ℕ → Finset X := fun E i => (F i).filter fun x => x ∈ E
  have hA : ∀ E i x, x ∈ A E i ↔ x ∈ F i ∧ x ∈ E := fun E i x => Finset.mem_filter
  let f : Set X → Finset Γ × ℕ → ℝ := fun E i => (A E i).card / (F i).card
  have hf : ∀ E i, f E i ∈ Set.Icc (0 : ℝ) 1 := fun E i =>
    ⟨by positivity, (div_le_one (hF0 i)).2 (by exact_mod_cast Finset.card_filter_le _ _)⟩
  have hlim : ∀ E, ∃ L, Filter.Tendsto (f E) 𝒰 (𝓝 L) := by
    intro E
    obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map (f E))
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' (hf E))))
    exact ⟨L, hL⟩
  choose μ hμ using hlim
  refine h ⟨μ, ⟨fun E _ => ge_of_tendsto' (hμ E) fun i => (hf E i).1, ?_, ?_⟩, ?_⟩
  · refine tendsto_nhds_unique (hμ Set.univ) ?_
    have h2 : f Set.univ = fun _ => 1 := by
      funext i
      have h3 : A Set.univ i = F i := Finset.ext fun x => by
        rw [hA]
        exact and_iff_left trivial
      simp only [f]
      rw [h3]
      exact div_self (hF0 i).ne'
    rw [h2]
    exact tendsto_const_nhds
  · intro E _ G _ hEG
    refine tendsto_nhds_unique (hμ (E ∪ G)) ?_
    have h2 : f (E ∪ G) = fun i => f E i + f G i := by
      funext i
      have h3 : A (E ∪ G) i = A E i ∪ A G i := Finset.ext fun x => by
        rw [Finset.mem_union, hA, hA, hA, Set.mem_union, and_or_left]
      have h4 : Disjoint (A E i) (A G i) := Finset.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 hEG ((hA _ _ _).1 hx).2 ((hA _ _ _).1 hx').2
      simp only [f]
      rw [h3, Finset.card_union_of_disjoint h4, Nat.cast_add, add_div]
    rw [h2]
    exact (hμ E).add (hμ G)
  · intro g E _
    have h2 : Filter.Tendsto (fun i => f ((fun x => g • x) '' E) i - f E i) 𝒰 (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) (hF g)
      obtain ⟨h3, h4⟩ := card_move g (hA ((fun x => g • x) '' E) i) (hA E i)
      have h3' : ((A ((fun x => g • x) '' E) i).card : ℝ) ≤
          (A E i).card + (((F i).image fun x => g • x) \ F i).card := by exact_mod_cast h3
      have h4' : ((A E i).card : ℝ) ≤ (A ((fun x => g • x) '' E) i).card +
          (((F i).image fun x => g • x) \ F i).card := by exact_mod_cast h4
      simp only [f]
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (hF0 i), div_le_div_iff_of_pos_right (hF0 i),
        abs_le]
      constructor <;> linarith
    have h3 := tendsto_nhds_unique ((hμ _).sub (hμ E)) h2
    linarith

/-- Expansion can be applied successively. -/
theorem card_pow_smul [DecidableEq Γ] [DecidableEq X] {S : Finset Γ} {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ F : Finset X, c * (F.card : ℝ) ≤ (S • F).card) (k : ℕ) (F : Finset X) :
    c ^ k * (F.card : ℝ) ≤ (S ^ k • F).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_smul]
    calc c * c ^ k * (F.card : ℝ) = c * (c ^ k * F.card) := by ring
      _ ≤ c * (S ^ k • F).card := mul_le_mul_of_nonneg_left ih hc
      _ ≤ _ := hS _

/-- Expansion by a factor greater than one gives expansion by any factor, with a symmetric finite set
of moves that contains the identity. -/
theorem symmetric_of_expansion [DecidableEq X] {S₀ : Finset Γ} {ε : ℝ} (hε : 0 < ε)
    (hS₀ : ∀ F : Finset X, (1 + ε) * (F.card : ℝ) ≤ (S₀ • F).card) (n : ℕ) :
    ∃ S : Finset Γ, (1 : Γ) ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
      ∀ F : Finset X, n * F.card ≤ (S • F).card := by
  classical
  let S₁ : Finset Γ := insert 1 (S₀ ∪ S₀⁻¹)
  have hS₁ : ∀ g, g ∈ S₁ ↔ g = 1 ∨ g ∈ S₀ ∨ g⁻¹ ∈ S₀ := fun g => by
    simp only [S₁, Finset.mem_insert, Finset.mem_union, Finset.mem_inv']
  have h2 : S₁⁻¹ = S₁ := by
    ext g
    rw [Finset.mem_inv', hS₁, hS₁, inv_inv, inv_eq_one]
    tauto
  have h3 : ∀ F : Finset X, (1 + ε) * (F.card : ℝ) ≤ (S₁ • F).card := fun F => by
    have h4 : S₀ • F ⊆ S₁ • F :=
      Finset.smul_subset_smul_right fun g hg => (hS₁ g).2 (Or.inr (Or.inl hg))
    exact (hS₀ F).trans (by exact_mod_cast Finset.card_le_card h4)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (n : ℝ) (by linarith : 1 < 1 + ε)
  refine ⟨S₁ ^ k, Finset.one_mem_pow (Finset.mem_insert_self _ _), fun s hs => ?_, fun F => ?_⟩
  · have h4 : s⁻¹ ∈ (S₁ ^ k)⁻¹ := Finset.inv_mem_inv hs
    rwa [← inv_pow, h2] at h4
  · have h4 := card_pow_smul (by linarith) h3 k F
    have h5 := (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg F.card)).trans h4
    exact_mod_cast h5

/-- **Expansion by any factor**, if there is no invariant probability on all subsets. -/
theorem exists_symmetric_expansion [DecidableEq X]
    (h : ¬HasInvariantProb Γ (Set.univ : Set (Set X))) (n : ℕ) :
    ∃ S : Finset Γ, (1 : Γ) ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
      ∀ F : Finset X, n * F.card ≤ (S • F).card := by
  obtain ⟨S₀, ε, hε, hS₀⟩ := exists_expansion h
  exact symmetric_of_expansion hε hS₀ n

/-- Expansion by a symmetric set, in the form used in Section 8.1. -/
theorem expansion_inv [DecidableEq X] {S : Finset Γ} (hinv : ∀ s ∈ S, s⁻¹ ∈ S) {n : ℕ}
    (hS : ∀ F : Finset X, n * F.card ≤ (S • F).card) (F Z : Finset X)
    (hZ : ∀ z ∈ F, ∀ s ∈ S, s⁻¹ • z ∈ Z) : n * F.card ≤ Z.card := by
  refine (hS F).trans (Finset.card_le_card fun y hy => ?_)
  obtain ⟨s, hs, x, hx, rfl⟩ := Finset.mem_smul.1 hy
  have h := hZ x hx s⁻¹ (hinv s hs)
  rwa [inv_inv] at h

/-! ### Theorem 8.1 -/

/-- **Theorem 8.1 (clopen Tarski alternative).** A group acts by homeomorphisms on a countable regular
Hausdorff space `X`. The following are equivalent.

1. There is no invariant finitely additive probability on all subsets of `X`.
2. There is no invariant finitely additive probability on the clopen subsets of `X`.
3. For some `m ≥ 2` there is a decomposition of `X` into `m` copies with clopen pieces.
4. For every `m ≥ 2` there is one.

The paper assumes that `X` is nonempty. This is not needed. -/
theorem theorem81 [TopologicalSpace X] [ContinuousConstSMul Γ X] [T2Space X] [RegularSpace X]
    [Countable X] :
    [¬HasInvariantProb Γ (Set.univ : Set (Set X)),
      ¬HasInvariantProb Γ {E : Set X | IsClopen E},
      ∃ m, 2 ≤ m ∧ ∃ (S : Finset Γ) (P : Γ → Fin m → Set X),
        IsDecomposition S P ∧ ∀ s j, IsClopen (P s j),
      ∀ m, 2 ≤ m → ∃ (S : Finset Γ) (P : Γ → Fin m → Set X),
        IsDecomposition S P ∧ ∀ s j, IsClopen (P s j)].TFAE := by
  classical
  tfae_have 1 → 4 := by
    intro h m hm
    obtain ⟨S, h1, hinv, hS⟩ := exists_symmetric_expansion h (2 * m)
    obtain ⟨P, hP⟩ := clopen_decomposition (J := Fin m) (X := X) h1 (by rwa [Fintype.card_fin])
      (by rw [Fintype.card_fin]; exact expansion_inv hinv hS)
    exact ⟨S, P, hP⟩
  tfae_have 4 → 3 := fun h => ⟨2, le_rfl, h 2 le_rfl⟩
  tfae_have 3 → 2 := by
    rintro ⟨m, hm, S, P, hD, hP⟩
    exact hD.not_hasInvariantProb (by rwa [Fintype.card_fin]) isClopen_empty
      (fun _ hE _ hF => IsClopen.union hE hF)
      (fun g E hE => ⟨(Homeomorph.smul g).isClosedMap E hE.1, (Homeomorph.smul g).isOpenMap E hE.2⟩)
      hP
  tfae_have 2 → 1 := by
    rintro h ⟨μ, hμ, hinv⟩
    exact h ⟨μ, ⟨fun E _ => hμ.nonneg E trivial, hμ.univ, fun E _ F _ => hμ.add E trivial F trivial⟩,
      fun g E _ => hinv g E trivial⟩
  tfae_finish

/-! ### Corollary 8.2 -/

/-- **The transfer to free actions.** Expansion in the group itself gives the same expansion in every
free action, one orbit at a time. -/
theorem card_smul_of_free [DecidableEq Γ] [DecidableEq X] (hfree : IsFreeAction Γ X) {S : Finset Γ}
    {n : ℕ} (hS : ∀ F : Finset Γ, n * F.card ≤ (S • F).card) (F : Finset X) :
    n * F.card ≤ (S • F).card := by
  -- a representative of each orbit, and the group element that leads from it to a point
  let r : X → X := fun x => (Quotient.mk (MulAction.orbitRel Γ X) x).out
  have hr : ∀ x, ∃ g : Γ, g • r x = x := by
    intro x
    have h : (MulAction.orbitRel Γ X).r (r x) x := Quotient.exact (Quotient.out_eq _)
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  have hrg : ∀ (g : Γ) x, r (g • x) = r x := by
    intro g x
    have h : Quotient.mk (MulAction.orbitRel Γ X) (g • x) = Quotient.mk (MulAction.orbitRel Γ X) x :=
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
    exact congrArg Quotient.out h
  choose γ hγ using hr
  have hcancel : ∀ (g h : Γ) (x : X), g • x = h • x → g = h := by
    intro g h x hx
    have h1 : (h⁻¹ * g) • x = x := by rw [mul_smul, hx, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hfree _ _ h1)).symm
  -- one orbit at a time
  have key : ∀ o ∈ F.image r,
      n * (F.filter fun x => r x = o).card ≤ ((S • F).filter fun y => r y = o).card := by
    intro o _
    have h1 : ((F.filter fun x => r x = o).image γ).card = (F.filter fun x => r x = o).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx' : r x = o := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have hy' : r y = o := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
      have hxy : γ x = γ y := hxy
      rw [← hγ x, ← hγ y, hxy, hx', hy']
    have h2 := hS ((F.filter fun x => r x = o).image γ)
    rw [h1] at h2
    refine h2.trans (Finset.card_le_card_of_injOn (fun g => g • o) ?_
      fun g _ h _ hgh => hcancel g h o hgh)
    intro g hg
    obtain ⟨s, hs, k, hk, rfl⟩ := Finset.mem_smul.1 (Finset.mem_coe.1 hg)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hxF, hxo⟩ := Finset.mem_filter.1 hx
    have h3 : (s • γ x) • o = s • x := by
      rw [smul_eq_mul, mul_smul, ← hxo, hγ]
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ?_)
    change (s • γ x) • o ∈ S • F ∧ r ((s • γ x) • o) = o
    rw [h3, hrg]
    exact ⟨Finset.smul_mem_smul hs hxF, hxo⟩
  have h1 : (S • F).card = ∑ o ∈ F.image r, ((S • F).filter fun y => r y = o).card :=
    Finset.card_eq_sum_card_fiberwise fun y hy => by
      obtain ⟨s, _, x, hx, rfl⟩ := Finset.mem_smul.1 (Finset.mem_coe.1 hy)
      rw [Finset.mem_coe, hrg]
      exact Finset.mem_image_of_mem r hx
  rw [h1, Finset.card_eq_sum_card_image r F, Finset.mul_sum]
  exact Finset.sum_le_sum key

/-- **Corollary 8.2 (one move list for all free actions).** Let the group be nonamenable and
`m ≥ 2`. One finite set `S` of moves, symmetric and containing the identity, gives a clopen
decomposition into `m` copies for every free action by homeomorphisms on a countable regular Hausdorff
space. -/
theorem corollary82_nonamenable.{u, v} {Γ : Type u} [Group Γ] (hΓ : ¬IsAmenable Γ) {m : ℕ}
    (hm : 2 ≤ m) : ∃ S : Finset Γ, (1 : Γ) ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
      ∀ (X : Type v) [MulAction Γ X] [TopologicalSpace X] [ContinuousConstSMul Γ X] [T2Space X]
        [RegularSpace X] [Countable X], IsFreeAction Γ X →
        ∃ P : Γ → Fin m → Set X, IsDecomposition S P ∧ ∀ s j, IsClopen (P s j) := by
  classical
  obtain ⟨S, h1, hinv, hS⟩ := exists_symmetric_expansion hΓ (2 * m)
  refine ⟨S, h1, hinv, fun X _ _ _ _ _ _ hfree => ?_⟩
  exact clopen_decomposition (J := Fin m) (X := X) h1 (by rwa [Fintype.card_fin])
    (by rw [Fintype.card_fin]; exact expansion_inv hinv (card_smul_of_free hfree hS))

/-- An amenable group has an invariant finitely additive probability on all subsets of every nonempty
set on which it acts. -/
theorem IsAmenable.hasInvariantProb [Nonempty X] (hΓ : IsAmenable Γ) :
    HasInvariantProb Γ (Set.univ : Set (Set X)) := by
  obtain ⟨μ, hμ, hinv⟩ := hΓ
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun E => μ {g | g • x₀ ∈ E}, ⟨fun E _ => hμ.nonneg _ trivial, ?_, fun E _ F _ hEF => ?_⟩,
    fun g E _ => ?_⟩
  · have h : {g : Γ | g • x₀ ∈ (Set.univ : Set X)} = Set.univ := Set.eq_univ_of_forall fun _ => trivial
    change μ {g : Γ | g • x₀ ∈ (Set.univ : Set X)} = 1
    rw [h, hμ.univ]
  · exact hμ.add {g | g • x₀ ∈ E} trivial {g | g • x₀ ∈ F} trivial
      (Set.disjoint_left.2 fun _ hg hg' => Set.disjoint_left.1 hEF hg hg')
  · have h : {h : Γ | h • x₀ ∈ (fun x => g • x) '' E} =
        (fun k : Γ => g • k) '' {h : Γ | h • x₀ ∈ E} := by
      ext h
      constructor
      · rintro ⟨x, hx, hxh⟩
        have hxh : g • x = h • x₀ := hxh
        refine ⟨g⁻¹ * h, ?_, ?_⟩
        · change (g⁻¹ * h) • x₀ ∈ E
          rwa [mul_smul, ← hxh, inv_smul_smul]
        · change g * (g⁻¹ * h) = h
          group
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k • x₀, hk, (mul_smul g k x₀).symm⟩
    change μ {h : Γ | h • x₀ ∈ (fun x => g • x) '' E} = μ {g | g • x₀ ∈ E}
    rw [h]
    exact hinv g _ trivial

/-- **Corollary 8.2, amenable groups.** No action of an amenable group on a nonempty set has a finite
decomposition into two or more copies, even with arbitrary pieces. -/
theorem corollary82_amenable [Nonempty X] (hΓ : IsAmenable Γ) {m : ℕ} (hm : 2 ≤ m) (S : Finset Γ)
    (P : Γ → Fin m → Set X) : ¬IsDecomposition S P := fun hD =>
  hD.not_hasInvariantProb (by rwa [Fintype.card_fin]) (𝒜 := Set.univ) trivial
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) hΓ.hasInvariantProb

end Paper1
