import Paper1.Example65
import Paper1.TheoremCb
import Mathlib.Probability.ProductMeasure

/-!
# Paper 1: what the example rules out (Section 6.6, first two parts)

`IsExample66` lists the statements about the space `Y`, and `example66` says that one space has all the
properties in Sections 6.5 and 6.6. The third part of Section 6.6 is in `Paper1/FixedDistance.lean`.

If a continuous equivariant map from `Y` to a Hausdorff space takes the same value at a word of the family and
at another point of `Y`, then it is constant (`ClopenCover.constant_of_eq`). So it is constant or injective on
the translates of the words.
-/

namespace Paper1

open Topology MeasureTheory

/-! ### Partial transversals -/

/-- **Points of one orbit are connected on every sheet** (Section 6.6). A generator step on a source sheet
is followed by the reverse identity move. On the target sheet the reverse identity move comes first. -/
theorem reachable_smul {X : Type*} [MulAction (FreeGroup Bool) X] [TopologicalSpace X]
    [ContinuousConstSMul (FreeGroup Bool) X] {M : Finset (FreeGroup Bool)} (hM : basicMoves ⊆ M)
    (a : ThreeSheets) (g : FreeGroup Bool) :
    ∀ y : X, (sheetGraph M).Reachable (a, y) (a, g • y) := by
  have h1 : (1 : FreeGroup Bool) ∈ M := hM one_mem_basicMoves
  induction g using FreeGroup.induction_on with
  | one =>
    intro y
    rw [one_smul]
  | of i =>
    intro y
    have hi : FreeGroup.of i ∈ M := hM (of_mem_basicMoves i)
    cases a with
    | source l =>
      have e1 : (sheetGraph M).Adj (ThreeSheets.source l, y) (ThreeSheets.target, FreeGroup.of i • y) :=
        sheetGraph_adj_source.2 ⟨_, hi, rfl⟩
      have e2 : (sheetGraph M).Adj (ThreeSheets.source l, FreeGroup.of i • y)
          (ThreeSheets.target, FreeGroup.of i • y) :=
        sheetGraph_adj_source.2 ⟨1, h1, by rw [one_smul]⟩
      exact e1.reachable.trans e2.symm.reachable
    | target =>
      have e1 : (sheetGraph M).Adj (ThreeSheets.source false, y) (ThreeSheets.target, y) :=
        sheetGraph_adj_source.2 ⟨1, h1, by rw [one_smul]⟩
      have e2 : (sheetGraph M).Adj (ThreeSheets.source false, y)
          (ThreeSheets.target, FreeGroup.of i • y) := sheetGraph_adj_source.2 ⟨_, hi, rfl⟩
      exact e1.symm.reachable.trans e2.reachable
  | inv_of i ih =>
    intro y
    have h2 := ih ((FreeGroup.of i)⁻¹ • y)
    rw [smul_inv_smul] at h2
    exact h2.symm
  | mul g h hg hh =>
    intro y
    rw [mul_smul]
    exact (hh y).trans (hg _)

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- **The fair-coin probability** on the binary sequences (Section 6.6). -/
noncomputable def fairCoins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin

instance : IsProbabilityMeasure fairCoins := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Change the bit at the place `k`. -/
def flipBit (k : ℕ) (α : ℕ → Bool) : ℕ → Bool := fun i => if i = k then !α i else α i

/-- Flipping one bit preserves the fair-coin probability. -/
theorem measurePreserving_flipBit (k : ℕ) : MeasurePreserving (flipBit k) fairCoins fairCoins := by
  have h1 : ∀ i, Measurable fun x : Bool => if i = k then !x else x := fun i => measurable_of_finite _
  refine ⟨measurable_pi_iff.2 fun i => (h1 i).comp (measurable_pi_apply i), ?_⟩
  have h2 : ∀ i, coin.map (fun x : Bool => if i = k then !x else x) = coin := fun i => by
    by_cases h : i = k
    · simp only [h, if_true, coin]
      rw [Measure.map_smul, Measure.map_add _ _ (measurable_of_finite _),
        Measure.map_dirac' (measurable_of_finite _), Measure.map_dirac' (measurable_of_finite _)]
      · simp only [Bool.not_false, Bool.not_true]
        rw [add_comm]
      · exact (measurable_of_finite _).aemeasurable
    · simp only [h, if_false]
      exact Measure.map_id
  haveI : ∀ i, IsProbabilityMeasure (coin.map fun x : Bool => if i = k then !x else x) := fun i => by
    rw [h2 i]
    infer_instance
  have h3 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coin) h1
  simp only [h2] at h3
  exact h3

/-- **The coin-flip argument** (Section 6.6). Countably many Borel sets of binary sequences, each of which
meets every class of eventually equal sequences at most once, do not cover all binary sequences. Flip one
bit, at a fixed place, in all sequences of such a set. For different places the results are disjoint. They
all have the fair-coin probability of the set, so this probability is zero. -/
theorem exists_notMem_of_tail (B : ℕ → Set (ℕ → Bool)) (hB : ∀ n, MeasurableSet (B n))
    (ht : ∀ n, ∀ α ∈ B n, ∀ β ∈ B n, (∃ N, ∀ k, N ≤ k → α k = β k) → α = β) :
    ∃ α, ∀ n, α ∉ B n := by
  classical
  have h0 : ∀ n, fairCoins (B n) = 0 := by
    intro n
    by_contra hne
    let E : ℕ → Set (ℕ → Bool) := fun k => flipBit k ⁻¹' B n
    have hE : ∀ k, fairCoins (E k) = fairCoins (B n) := fun k =>
      (measurePreserving_flipBit k).measure_preimage (hB n).nullMeasurableSet
    have hEm : ∀ k, MeasurableSet (E k) := fun k => (measurePreserving_flipBit k).measurable (hB n)
    have hd : Pairwise (Function.onFun Disjoint E) := by
      intro k l hkl
      refine Set.disjoint_left.2 fun α hα hα' => hkl ?_
      have h1 : flipBit k α = flipBit l α := by
        refine ht n _ hα _ hα' ⟨max k l + 1, fun j hj => ?_⟩
        have h2 : j ≠ k := by omega
        have h3 : j ≠ l := by omega
        simp [flipBit, h2, h3]
      by_contra h3
      have h4 := congrFun h1 k
      simp only [flipBit, if_true, if_neg h3] at h4
      exact absurd h4 (by cases α k <;> decide)
    have h1 : fairCoins (⋃ k, E k) = ∑' k, fairCoins (E k) := measure_iUnion hd hEm
    simp only [hE] at h1
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at h1
    exact measure_ne_top fairCoins _ h1
  by_contra! h
  have h1 : (⋃ n, B n) = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (h x)
  have h2 : fairCoins (⋃ n, B n) ≤ ∑' n, fairCoins (B n) := measure_iUnion_le _
  rw [h1, measure_univ] at h2
  simp [h0] at h2

namespace ClopenCover

variable {Λ : Type*} {θ : Λ → ℕ → ℕ} (C : ClopenCover Λ θ)

/-- **Countably many Borel partial transversals do not cover the space** (Section 6.6). They do not even
cover the copy of the binary sequences on one sheet. The graph has the moves `1, a, b` and possibly more. -/
theorem not_covered {M : Finset (FreeGroup Bool)} (hM : basicMoves ⊆ M) (a : ThreeSheets)
    (T : ℕ → Set (ThreeSheets × C.space)) (hT : ∀ n, MeasurableSet[borel (ThreeSheets × C.space)] (T n))
    (ht : ∀ n, IsPartialTransversal (sheetGraph (X := C.space) M) (T n)) :
    ∃ α, (a, C.point α) ∉ ⋃ n, T n := by
  letI : MeasurableSpace (ThreeSheets × C.space) := borel _
  haveI : BorelSpace (ThreeSheets × C.space) := ⟨rfl⟩
  have hc : Continuous fun α => (a, C.point α) :=
    continuous_const.prodMk C.isClosedEmbedding_point.continuous
  obtain ⟨α, hα⟩ := exists_notMem_of_tail (fun n => (fun α => (a, C.point α)) ⁻¹' T n)
    (fun n => hc.measurable (hT n)) fun n α hα β hβ h => by
      obtain ⟨g, hg⟩ := C.orbit_iff.2 h
      have h1 := ht n _ hα _ hβ (by
        have h2 := reachable_smul hM a g (C.point α)
        rwa [hg] at h2)
      exact C.isClosedEmbedding_point.injective (congrArg Prod.snd h1)
  exact ⟨α, fun h => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
    exact hα n hn⟩

end ClopenCover

/-! ### Maps to countable spaces -/

/-- **The group elements `t_m`** (Section 6.6). Let `w` be a word of the family and `y ≠ w` a point of the
boundary. For any two points with different first letters some group element moves `y` close to the first
one and `w` close to the second one. It is the inverse of a long prefix of `w` that ends inside the word
`A⁻¹ B`, where `A` and `B` are the prefixes of length `m` of the two points. -/
theorem WordFamily.exists_pair (F : WordFamily) (α : ℕ → Bool) {y : Boundary} (hy : y ≠ F.word α)
    {x₁ x₂ : Boundary} (h0 : x₁ 0 ≠ x₂ 0) (m : ℕ) : ∃ t : FreeGroup Bool,
      (∀ k < m, (t • y : Boundary) k = x₁ k) ∧ ∀ k < m, (t • F.word α : Boundary) k = x₂ k := by
  classical
  -- the first position where the two words differ
  have h1 : ∃ n, F.word α n ≠ y n := by
    by_contra! h
    exact hy (Boundary.ext fun n => (h n).symm)
  let d := Nat.find h1
  have hd : F.word α d ≠ y d := Nat.find_spec h1
  have hd' : ∀ k < d, F.word α k = y k := fun k hk => not_not.1 (Nat.find_min h1 hk)
  -- the word `A⁻¹ B`
  let v : ℕ → Letter := fun j => if j < m then bar (x₁ (m - 1 - j)) else x₂ (j - m)
  have hv : Reduced (List.ofFn fun j : Fin (m + m) => v j) := by
    refine List.isChain_iff_getElem.2 fun j hj => ?_
    rw [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    change v (j + 1) ≠ bar (v j)
    rcases Nat.lt_trichotomy (j + 1) m with h2 | h2 | h2
    · have h3 : v (j + 1) = bar (x₁ (m - 1 - (j + 1))) := if_pos h2
      have h4 : v j = bar (x₁ (m - 1 - j)) := if_pos (by omega)
      rw [h3, h4, bar_bar]
      intro h5
      have h6 := x₁.reduced (m - 1 - (j + 1))
      rw [show m - 1 - (j + 1) + 1 = m - 1 - j by omega] at h6
      exact h6 h5.symm
    · have h3 : v (j + 1) = x₂ 0 := by
        have h4 : v (j + 1) = x₂ (j + 1 - m) := if_neg (by omega)
        rw [h4]
        exact congrArg x₂ (by omega)
      have h4 : v j = bar (x₁ 0) := by
        have h5 : v j = bar (x₁ (m - 1 - j)) := if_pos (by omega)
        rw [h5]
        exact congrArg (fun i => bar (x₁ i)) (by omega)
      rw [h3, h4, bar_bar]
      exact fun h5 => h0 h5.symm
    · have h3 : v (j + 1) = x₂ (j - m + 1) := by
        have h4 : v (j + 1) = x₂ (j + 1 - m) := if_neg (by omega)
        rw [h4]
        exact congrArg x₂ (by omega)
      have h4 : v j = x₂ (j - m) := if_neg (by omega)
      rw [h3, h4]
      exact x₂.reduced _
  obtain ⟨p, hp, h2⟩ := F.occurs _ hv (d + 1)
  have h3 : ∀ k, k < m + m → F.word α (p + k) = v k := by
    intro k hk
    have h4 := h2 α k (by rwa [List.length_ofFn])
    rw [List.getElem?_ofFn, dif_pos hk] at h4
    exact (Option.some.inj h4).symm
  refine ⟨(Boundary.pre (F.word α) (p + m))⁻¹, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Boundary.inv_pre_smul hd' hd (by omega) k (by omega),
      show p + m - 1 - k = p + (m - 1 - k) by omega, h3 _ (by omega)]
    have h4 : v (m - 1 - k) = bar (x₁ (m - 1 - (m - 1 - k))) := if_pos (by omega)
    rw [h4, bar_bar]
    exact congrArg x₁ (by omega)
  · rw [Boundary.inv_pre_smul_self]
    change F.word α (p + m + k) = x₂ k
    rw [Nat.add_assoc, h3 _ (by omega)]
    have h4 : v (m + k) = x₂ (m + k - m) := if_neg (by omega)
    rw [h4]
    exact congrArg x₂ (by omega)

namespace ClopenCover

variable {Λ : Type*} {θ : Λ → ℕ → ℕ} (C : ClopenCover Λ θ)
variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction (FreeGroup Bool) Z] {f : C.space → Z}

/-- **One coincidence makes a map constant.** Let `f` be a continuous equivariant map from `Y` to a Hausdorff
space with an action. If `f` takes the same value at a word of the family and at another point of `Y`, then
`f` is constant. -/
theorem constant_of_eq (hf : Continuous f) (hfg : ∀ (g : FreeGroup Bool) y, f (g • y) = g • f y)
    {α : ℕ → Bool} {y : C.space} (hy : y ≠ C.point α) (h : f y = f (C.point α)) :
    ∀ x₁ x₂, f x₁ = f x₂ := by
  -- points with different first letters
  have h1 : ∀ x₁ x₂ : C.space, (x₁ : Boundary) 0 ≠ (x₂ : Boundary) 0 → f x₁ = f x₂ := by
    intro x₁ x₂ h0
    by_contra hne
    obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation hne
    obtain ⟨A', hA', eA⟩ := isOpen_induced_iff.1 (hA.preimage hf)
    obtain ⟨B', hB', eB⟩ := isOpen_induced_iff.1 (hB.preimage hf)
    have h2 : (x₁ : Boundary) ∈ A' := by
      have h3 : x₁ ∈ f ⁻¹' A := hxA
      rwa [← eA] at h3
    have h3 : (x₂ : Boundary) ∈ B' := by
      have h3 : x₂ ∈ f ⁻¹' B := hxB
      rwa [← eB] at h3
    obtain ⟨m₁, h4⟩ := Boundary.exists_prefix_subset hA' h2
    obtain ⟨m₂, h5⟩ := Boundary.exists_prefix_subset hB' h3
    obtain ⟨t, h6, h7⟩ := C.words.exists_pair α (y := y)
      (fun h8 => hy (Subtype.ext h8)) h0 (max m₁ m₂)
    have h8 : t • y ∈ f ⁻¹' A := by
      rw [← eA]
      exact h4 _ fun k hk => h6 k (hk.trans_le (le_max_left _ _))
    have h9 : t • C.point α ∈ f ⁻¹' B := by
      rw [← eB]
      exact h5 _ fun k hk => h7 k (hk.trans_le (le_max_right _ _))
    have h10 : f (t • y) = f (t • C.point α) := by rw [hfg, hfg, h]
    have h11 : f (t • y) ∈ B := by
      rw [h10]
      exact h9
    exact Set.disjoint_left.1 hAB h8 h11
  -- a third point whose first letter differs from both
  intro x₁ x₂
  have h2 : ∀ l l' : Letter, ∃ l'' : Letter, l ≠ l'' ∧ l'' ≠ l' := by decide
  have h3 : ∀ l : Letter, l ≠ bar l := by decide
  obtain ⟨l, h4, h5⟩ := h2 ((x₁ : Boundary) 0) ((x₂ : Boundary) 0)
  obtain ⟨g, hg⟩ := Boundary.exists_smul_prefix (x₁ : Boundary) ⟨fun _ => l, fun _ => h3 l⟩ 1
  have h6 : ((g • x₁ : C.space) : Boundary) 0 = l := hg 0 Nat.zero_lt_one
  exact (h1 x₁ (g • x₁) (by rwa [h6])).trans (h1 (g • x₁) x₂ (by rwa [h6]))

/-- A continuous equivariant map from `Y` to a Hausdorff space with an action is constant, or it is injective
on the set of all translates of the words of the family. -/
theorem constant_or_injOn (hf : Continuous f) (hfg : ∀ (g : FreeGroup Bool) y, f (g • y) = g • f y) :
    (∀ x₁ x₂, f x₁ = f x₂) ∨
      Set.InjOn f {y | ∃ (g : FreeGroup Bool) (α : ℕ → Bool), g • C.point α = y} := by
  by_cases h : ∀ x₁ x₂, f x₁ = f x₂
  · exact Or.inl h
  · refine Or.inr ?_
    rintro _ ⟨g, α, rfl⟩ _ ⟨g', β, rfl⟩ h1
    by_contra hne
    refine h (C.constant_of_eq hf hfg (α := α) (y := g⁻¹ • g' • C.point β) (fun h2 => hne ?_) ?_)
    · rw [inv_smul_eq_iff] at h2
      exact h2.symm
    · rw [hfg, ← h1, hfg, inv_smul_smul]

/-- **Maps to countable Hausdorff spaces are constant** (Section 6.6). The value is fixed by the group. -/
theorem constant_of_countable [Countable Z] (hf : Continuous f)
    (hfg : ∀ (g : FreeGroup Bool) y, f (g • y) = g • f y) :
    ∃ z, (∀ y, f y = z) ∧ ∀ g : FreeGroup Bool, g • z = z := by
  have h1 : ¬Function.Injective fun α => f (C.point α) := fun h => by
    -- the space of binary sequences is not countable
    haveI : Countable (ℕ → Bool) := h.countable
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := he fun k => !(e k k)
    have h2 := congrFun hn n
    simp at h2
  obtain ⟨α, β, h2, h3⟩ : ∃ α β, f (C.point α) = f (C.point β) ∧ α ≠ β := by
    simpa [Function.Injective] using h1
  have h4 := C.constant_of_eq hf hfg
    (fun h => h3 (C.isClosedEmbedding_point.injective h)) h2
  exact ⟨f (C.point α), fun y => h4 _ _, fun g => by rw [← hfg]; exact h4 _ _⟩

end ClopenCover

/-- At a point fixed by the group the graph has only one target for two sources, so it violates Hall's
inequality. -/
theorem not_hallOn_of_fixed {Z : Type*} [TopologicalSpace Z] [MulAction (FreeGroup Bool) Z]
    [ContinuousConstSMul (FreeGroup Bool) Z] {z : Z} (hz : ∀ g : FreeGroup Bool, g • z = z)
    (M : Finset (FreeGroup Bool)) : ¬HallOn (sheetGraph (X := Z) M) Set.univ 0 := by
  classical
  intro h
  have h1 := h {(ThreeSheets.source false, z), (ThreeSheets.source true, z)}
    {(ThreeSheets.target, z)} (fun _ _ => Set.mem_univ _) fun p hp q _ hpq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl
      · obtain ⟨g, _, rfl⟩ := sheetGraph_adj_source.1 hpq
        rw [hz]
      · obtain ⟨g, _, rfl⟩ := sheetGraph_adj_source.1 hpq
        rw [hz]
  rw [Finset.card_pair (by simp), Finset.card_singleton] at h1
  norm_num at h1

/-- **No reduction to a countable action** (Section 6.6). If there is a continuous equivariant map from `Y`
to a countable Hausdorff space `Z` with an action by homeomorphisms, then the graph over `Z` violates even
the ordinary Hall inequality. The graph over `Y` has Hall margin 1. -/
theorem ClopenCover.no_countable_reduction {Λ : Type*} {θ : Λ → ℕ → ℕ} (C : ClopenCover Λ θ) {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] [Countable Z] [MulAction (FreeGroup Bool) Z]
    [ContinuousConstSMul (FreeGroup Bool) Z] {f : C.space → Z} (hf : Continuous f)
    (hfg : ∀ (g : FreeGroup Bool) y, f (g • y) = g • f y) (M : Finset (FreeGroup Bool)) :
    ¬HallOn (sheetGraph (X := Z) M) Set.univ 0 := by
  obtain ⟨z, _, hz⟩ := C.constant_of_countable hf hfg
  exact not_hallOn_of_fixed hz M

/-- **What the example rules out** (Section 6.6).

* `transversals`: take the graph on the three sheets over `Y` with the moves `1, a, b` and possibly more.
  Countably many Borel partial transversals do not cover any of the three sheets.
* `maps`: every continuous equivariant map from `Y` to a countable Hausdorff space with an action of the free
  group is constant.
* `no_reduction`: so if there is such a map to `Z`, then the graph over `Z` violates the ordinary Hall
  inequality. -/
structure IsExample66.{u} (Y : SubMulAction (FreeGroup Bool) Boundary) : Prop where
  transversals : ∀ (M : Finset (FreeGroup Bool)) (a : ThreeSheets) (T : ℕ → Set (ThreeSheets × Y)),
    basicMoves ⊆ M → (∀ n, MeasurableSet[borel (ThreeSheets × Y)] (T n)) →
    (∀ n, IsPartialTransversal (sheetGraph (X := Y) M) (T n)) → ∃ y, (a, y) ∉ ⋃ n, T n
  maps : ∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] [Countable Z] [MulAction (FreeGroup Bool) Z]
    (f : Y → Z), Continuous f → (∀ (g : FreeGroup Bool) y, f (g • y) = g • f y) → ∃ z, ∀ y, f y = z
  no_reduction : ∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] [Countable Z]
    [MulAction (FreeGroup Bool) Z] [ContinuousConstSMul (FreeGroup Bool) Z] (f : Y → Z), Continuous f →
    (∀ (g : FreeGroup Bool) y, f (g • y) = g • f y) →
    ∀ M : Finset (FreeGroup Bool), ¬HallOn (sheetGraph (X := Z) M) Set.univ 0

theorem ClopenCover.isExample66.{u} {Λ : Type*} {θ : Λ → ℕ → ℕ} (C : ClopenCover Λ θ) :
    IsExample66.{u} C.space where
  transversals _ a T hM hT ht := by
    obtain ⟨α, h⟩ := C.not_covered hM a T hT ht
    exact ⟨_, h⟩
  maps _ _ _ _ _ _ hf hfg := by
    obtain ⟨z, hz, _⟩ := C.constant_of_countable hf hfg
    exact ⟨z, hz⟩
  no_reduction _ _ _ _ _ _ _ hf hfg M := C.no_countable_reduction hf hfg M

/-- **Sections 6.5 and 6.6.** One space `Y` has all the properties in `IsExample65` and `IsExample66`. So
Theorem C(c) covers the three sheets over `Y` by clopen sets, although countably many Borel partial
transversals do not cover them. -/
theorem example66.{u} : ∃ Y : SubMulAction (FreeGroup Bool) Boundary,
    IsExample65 Y ∧ IsExample66.{u} Y := by
  haveI : Nonempty ThreeSheets := ⟨ThreeSheets.target⟩
  obtain ⟨C⟩ := exists_clopenCover ThreeSheets fun _ j => 2 * (2 * (13 * j ^ 2))
  exact ⟨C.space, C.isExample65 Function.injective_id fun _ _ => le_rfl, C.isExample66⟩

end Paper1
