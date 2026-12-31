import Paper1.Decomposition
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Combinatorics.Pigeonhole

/-!
# Paper 1: comparing two sets (Section 8.4)

`corollary84` is Corollary 8.4.
-/

namespace Paper1

open Topology
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-! ### Equidecomposable sets and paradoxical sets -/

variable (Γ) in
/-- **Equidecomposable sets** (Section 8.4), with pieces from the family `𝒜`. There are finitely many
pieces `p i` in `𝒜` and moves `g i` such that the `p i` partition `P` and the translates `g i • p i`
partition `Q`. -/
def Equidecomposable (𝒜 : Set (Set X)) (P Q : Set X) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Set X) (g : Fin n → Γ), (∀ i, p i ∈ 𝒜) ∧
    (⋃ i, p i = P ∧ Pairwise fun i j => Disjoint (p i) (p j)) ∧
    (⋃ i, (fun x => g i • x) '' p i = Q ∧
      Pairwise fun i j => Disjoint ((fun x => g i • x) '' p i) ((fun x => g j • x) '' p j))

variable (Γ) in
/-- **Paradoxical sets** (Section 8.4): two disjoint subsets of `P` are each equidecomposable with
`P`. The pieces are arbitrary. -/
def Paradoxical (P : Set X) : Prop :=
  ∃ A B : Set X, A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧
    Equidecomposable Γ Set.univ P A ∧ Equidecomposable Γ Set.univ P B

/-- The relation is symmetric. -/
theorem Equidecomposable.symm {𝒜 : Set (Set X)} {P Q : Set X}
    (h𝒜 : ∀ (g : Γ), ∀ E ∈ 𝒜, (fun x => g • x) '' E ∈ 𝒜) (h : Equidecomposable Γ 𝒜 P Q) :
    Equidecomposable Γ 𝒜 Q P := by
  obtain ⟨n, p, g, hp, h1, h2⟩ := h
  have e : ∀ i, (fun x => (g i)⁻¹ • x) '' ((fun x => g i • x) '' p i) = p i := fun i => by
    rw [Set.image_image]
    simp
  refine ⟨n, fun i => (fun x => g i • x) '' p i, fun i => (g i)⁻¹, fun i => h𝒜 _ _ (hp i), h2, ?_⟩
  simpa only [e] using h1

/-- Any finite index set can be used for the pieces. -/
theorem Equidecomposable.of_finite {ι : Type*} [Finite ι] {𝒜 : Set (Set X)} {P Q : Set X}
    (p : ι → Set X) (g : ι → Γ) (hp : ∀ i, p i ∈ 𝒜)
    (h1 : ⋃ i, p i = P ∧ Pairwise fun i j => Disjoint (p i) (p j))
    (h2 : ⋃ i, (fun x => g i • x) '' p i = Q ∧
      Pairwise fun i j => Disjoint ((fun x => g i • x) '' p i) ((fun x => g j • x) '' p j)) :
    Equidecomposable Γ 𝒜 P Q := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun i => p (e.symm i), fun i => g (e.symm i), fun i => hp _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← h1.1]
    exact e.symm.surjective.iUnion_comp fun i => p i
  · exact fun i j hij => h1.2 fun h => hij (e.symm.injective h)
  · rw [← h2.1]
    exact e.symm.surjective.iUnion_comp fun i => (fun x => g i • x) '' p i
  · exact fun i j hij => h2.2 fun h => hij (e.symm.injective h)

/-- A decomposition into two copies in the sense of Section 8.1 makes the whole space paradoxical. -/
theorem IsDecomposition.paradoxical {S : Finset Γ} {P : Γ → Fin 2 → Set X}
    (h : IsDecomposition S P) : Paradoxical Γ (Set.univ : Set X) := by
  have key : ∀ j, Equidecomposable Γ Set.univ (Set.univ : Set X) (⋃ s : S, P s j) := by
    intro j
    refine Equidecomposable.symm (fun _ _ _ => trivial) (Equidecomposable.of_finite
      (fun s : S => P s j) (fun s => (s : Γ)) (fun _ => trivial) ⟨rfl, ?_⟩ ⟨?_, ?_⟩)
    · intro s t hst
      refine Set.disjoint_left.2 fun x hx hx' => hst (Subtype.ext ?_)
      exact congrArg Prod.fst ((h.source x).unique (y₁ := ((s : Γ), j)) (y₂ := ((t : Γ), j))
        ⟨s.2, hx⟩ ⟨t.2, hx'⟩)
    · refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨s, ⟨hs, hz⟩, _⟩ := h.target j z
      exact Set.mem_iUnion.2 ⟨⟨s, hs⟩, hz⟩
    · intro s t hst
      refine Set.disjoint_left.2 fun z hz hz' => hst (Subtype.ext ?_)
      exact (h.target j z).unique ⟨s.2, hz⟩ ⟨t.2, hz'⟩
  refine ⟨⋃ s : S, P s 0, ⋃ s : S, P s 1, Set.subset_univ _, Set.subset_univ _, ?_, key 0, key 1⟩
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx'
  have e : (0 : Fin 2) = 1 := congrArg Prod.snd ((h.source x).unique
    (y₁ := ((s : Γ), (0 : Fin 2))) (y₂ := ((t : Γ), (1 : Fin 2))) ⟨s.2, hs⟩ ⟨t.2, ht⟩)
  exact absurd e (by decide)

/-- An equidecomposition is an injection that uses finitely many moves. -/
theorem Equidecomposable.exists_map {𝒜 : Set (Set X)} {P Q : Set X}
    (h : Equidecomposable Γ 𝒜 P Q) :
    ∃ (S : Finset Γ) (f : X → X), (∀ x ∈ P, f x ∈ Q ∧ ∃ s ∈ S, s • x = f x) ∧ Set.InjOn f P := by
  classical
  obtain ⟨n, p, g, _, ⟨h1, _⟩, h2, h3⟩ := h
  have h4 : ∀ x, ∃ i : Option (Fin n), x ∈ P → ∃ j, i = some j ∧ x ∈ p j := by
    intro x
    by_cases hx : x ∈ P
    · rw [← h1] at hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      exact ⟨some j, fun _ => ⟨j, rfl, hj⟩⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose k hk using h4
  let f : X → X := fun x => (k x).elim x fun j => g j • x
  have hf : ∀ x ∈ P, ∃ j, x ∈ p j ∧ f x = g j • x := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := hk x hx
    refine ⟨j, hxj, ?_⟩
    simp only [f, hj, Option.elim]
  refine ⟨Finset.univ.image g, f, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨j, hj, e⟩ := hf x hx
    refine ⟨?_, g j, Finset.mem_image_of_mem _ (Finset.mem_univ _), e.symm⟩
    rw [e, ← h2]
    exact Set.mem_iUnion.2 ⟨j, x, hj, rfl⟩
  · obtain ⟨i, hi, e⟩ := hf x hx
    obtain ⟨j, hj, e'⟩ := hf y hy
    have e2 : g i • x = g j • y := by rw [← e, ← e', hxy]
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (h3 hne) ⟨x, hi, rfl⟩ ⟨y, hj, e2.symm⟩
    subst hij
    exact MulAction.injective (g i) e2

/-! ### Expansion from one set into another -/

/-- Every finite subset `E` of `P` has at least `n |E|` translates in `Q`, under the moves in `S`:
this is `|SE ∩ Q| ≥ n |E|`. -/
def Expands (S : Finset Γ) (P Q : Set X) (n : ℕ) : Prop :=
  ∀ E Y : Finset X, (∀ x ∈ E, x ∈ P) → (∀ x ∈ E, ∀ s ∈ S, s • x ∈ Q → s • x ∈ Y) →
    n * E.card ≤ Y.card

theorem Expands.mono {S : Finset Γ} {P Q : Set X} {m n : ℕ} (h : Expands S P Q n) (hmn : m ≤ n) :
    Expands S P Q m := fun E Y hE hY => (Nat.mul_le_mul_right _ hmn).trans (h E Y hE hY)

theorem Expands.mul [DecidableEq Γ] {A B : Finset Γ} {P Q R : Set X} {m n : ℕ}
    (hB : Expands B P Q n) (hA : Expands A Q R m) : Expands (A * B) P R (m * n) := by
  classical
  intro E Y hE hY
  let F : Finset X := (B • E).filter fun x => x ∈ Q
  have h1 : n * E.card ≤ F.card := hB E F hE fun x hx s hs hQ =>
    Finset.mem_filter.2 ⟨Finset.smul_mem_smul hs hx, hQ⟩
  have h2 : m * F.card ≤ Y.card := by
    refine hA F Y (fun x hx => (Finset.mem_filter.1 hx).2) fun y hy a ha hR => ?_
    obtain ⟨b, hb, x, hx, rfl⟩ := Finset.mem_smul.1 (Finset.mem_filter.1 hy).1
    rw [smul_smul] at hR ⊢
    exact hY x hx _ (Finset.mul_mem_mul ha hb) hR
  calc m * n * E.card = m * (n * E.card) := Nat.mul_assoc _ _ _
    _ ≤ m * F.card := Nat.mul_le_mul_left _ h1
    _ ≤ Y.card := h2

/-- A paradoxical set expands by a factor two, hence by any power of two. -/
theorem Paradoxical.exists_expands [DecidableEq Γ] {P : Set X} (h : Paradoxical Γ P) (k : ℕ) :
    ∃ B : Finset Γ, Expands B P P (2 ^ k) := by
  classical
  obtain ⟨A, B, hA, hB, hAB, h1, h2⟩ := h
  obtain ⟨S, f, hf, hfi⟩ := h1.exists_map
  obtain ⟨T, u, hu, hui⟩ := h2.exists_map
  have h3 : Expands (S ∪ T) P P 2 := by
    intro E Y hE hY
    have h4 : Disjoint (E.image f) (E.image u) := by
      refine Finset.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x', hx', e⟩ := Finset.mem_image.1 hy'
      have h5 := (hu x' (hE x' hx')).1
      rw [e] at h5
      exact Set.disjoint_left.1 hAB (hf x (hE x hx)).1 h5
    have h6 : (E.image f).card = E.card := Finset.card_image_of_injOn fun x hx y hy =>
      hfi (hE x (Finset.mem_coe.1 hx)) (hE y (Finset.mem_coe.1 hy))
    have h7 : (E.image u).card = E.card := Finset.card_image_of_injOn fun x hx y hy =>
      hui (hE x (Finset.mem_coe.1 hx)) (hE y (Finset.mem_coe.1 hy))
    have h8 : E.image f ∪ E.image u ⊆ Y := by
      refine Finset.union_subset ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨h9, s, hs, e⟩ := hf x (hE x hx)
        rw [← e] at h9 ⊢
        exact hY x hx s (Finset.mem_union_left _ hs) (hA h9)
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨h9, s, hs, e⟩ := hu x (hE x hx)
        rw [← e] at h9 ⊢
        exact hY x hx s (Finset.mem_union_right _ hs) (hB h9)
    calc 2 * E.card = (E.image f).card + (E.image u).card := by rw [h6, h7, two_mul]
      _ = (E.image f ∪ E.image u).card := (Finset.card_union_of_disjoint h4).symm
      _ ≤ Y.card := Finset.card_le_card h8
  induction k with
  | zero =>
    refine ⟨{1}, fun E Y hE hY => ?_⟩
    rw [pow_zero, one_mul]
    refine Finset.card_le_card fun x hx => ?_
    have h5 := hY x hx 1 (Finset.mem_singleton_self _)
    rw [one_smul] at h5
    exact h5 (hE x hx)
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(S ∪ T) * C, ?_⟩
    rw [pow_succ']
    exact hC.mul h3

/-- **Expand first, then move.** Let `P` be covered by at most `N` translates `t • Q`, `t ∈ T`, and start with a finite
subset `E` of `P`. By the pigeonhole principle one of these translates contains at least `n |E|` points of `BE ∩ P`,
and `t⁻¹` moves them to `Q`. -/
theorem Expands.trans_cover [DecidableEq Γ] {B T : Finset Γ} {P Q : Set X} {n N : ℕ}
    (hB : Expands B P P (n * N)) (hN : T.card ≤ N) (hT : P ⊆ ⋃ t ∈ T, (fun x => t • x) '' Q) :
    Expands (T⁻¹ * B) P Q n := by
  classical
  intro E Y hE hY
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hcover : ∀ y, y ∈ P → ∃ t ∈ T, t⁻¹ • y ∈ Q := by
    intro y hy
    obtain ⟨t, ht, q, hq, rfl⟩ := Set.mem_iUnion₂.1 (hT hy)
    exact ⟨t, ht, by rwa [inv_smul_smul]⟩
  choose! τ hτT hτQ using hcover
  let F : Finset X := (B • E).filter fun x => x ∈ P
  have hF : ∀ y ∈ F, y ∈ P := fun y hy => (Finset.mem_filter.1 hy).2
  have h1 : T.card * (n * E.card) ≤ F.card :=
    calc T.card * (n * E.card) ≤ N * (n * E.card) := Nat.mul_le_mul_right _ hN
      _ = n * N * E.card := by ring
      _ ≤ F.card := hB E F hE fun x hx s hs hP =>
        Finset.mem_filter.2 ⟨Finset.smul_mem_smul hs hx, hP⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun y hy => hτT y (hF y hy)) ⟨τ x₀, hτT x₀ (hE x₀ hx₀)⟩ h1
  refine ht.trans (Finset.card_le_card_of_injOn (fun y => t⁻¹ • y) (fun y hy => ?_)
    (MulAction.injective t⁻¹).injOn)
  obtain ⟨hyF, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
  obtain ⟨b, hb, x, hx, rfl⟩ := Finset.mem_smul.1 (Finset.mem_filter.1 hyF).1
  have h2 := hτQ _ (hF _ hyF)
  rw [smul_smul] at h2
  have h3 := hY x hx _ (Finset.mul_mem_mul (Finset.inv_mem_inv (hτT _ (hF _ hyF))) hb) h2
  rwa [mul_smul] at h3

/-- **Move first, then expand.** Let `Q` be covered by at most `N` translates `u • P`, `u ∈ U`, and start with a finite
subset `F` of `Q`. By the pigeonhole principle one of these translates contains at least `|F| / N` points of `F`. Move
them into `P` by `u⁻¹` and expand by `B`. -/
theorem Expands.cover_trans [DecidableEq Γ] {B U : Finset Γ} {P Q : Set X} {n N : ℕ}
    (hB : Expands B P P (n * N)) (hN : U.card ≤ N) (hU : Q ⊆ ⋃ u ∈ U, (fun x => u • x) '' P) :
    Expands (B * U⁻¹) Q P n := by
  classical
  intro F Y hF hY
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hcover : ∀ y, y ∈ Q → ∃ u ∈ U, u⁻¹ • y ∈ P := by
    intro y hy
    obtain ⟨u, hu, p, hp, rfl⟩ := Set.mem_iUnion₂.1 (hU hy)
    exact ⟨u, hu, by rwa [inv_smul_smul]⟩
  choose! τ hτU hτP using hcover
  have hU0 : U.Nonempty := ⟨τ x₀, hτU x₀ (hF x₀ hx₀)⟩
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hU0.card_pos.trans_le hN
  have h1 : U.card • ((F.card : ℚ) / N) ≤ F.card := by
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hN0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (Nat.cast_nonneg _)
  obtain ⟨u, _, hu⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun y hy => hτU y (hF y hy)) hU0 h1
  rw [div_le_iff₀ hN0] at hu
  have h2 : F.card ≤ (F.filter fun y => τ y = u).card * N := by exact_mod_cast hu
  have h3 : ((F.filter fun y => τ y = u).image fun x => u⁻¹ • x).card =
      (F.filter fun y => τ y = u).card := Finset.card_image_of_injective _ (MulAction.injective u⁻¹)
  calc n * F.card ≤ n * ((F.filter fun y => τ y = u).card * N) := Nat.mul_le_mul_left _ h2
    _ = n * N * ((F.filter fun y => τ y = u).image fun x => u⁻¹ • x).card := by rw [h3]; ring
    _ ≤ Y.card := by
      refine hB _ Y ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hxF, rfl⟩ := Finset.mem_filter.1 hx
        exact hτP x (hF x hxF)
      · intro y hy b hb hP
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hxF, rfl⟩ := Finset.mem_filter.1 hx
        rw [smul_smul] at hP ⊢
        exact hY x hxF _ (Finset.mul_mem_mul hb (Finset.inv_mem_inv (hτU x (hF x hxF)))) hP

/-! ### The two tagged copies as a space of their own -/

/-- The two tagged copies: the points of `P` with the tag `false`, and those of `Q` with the tag `true`. -/
abbrev Tagged (P Q : Set X) : Type _ := {v : Bool × X // v.2 ∈ bif v.1 then Q else P}

section Tagged

variable {P Q : Set X}

/-- A point of `P` in its copy. -/
def Tagged.left (x : X) (hx : x ∈ P) : Tagged P Q := ⟨(false, x), hx⟩

/-- A point of `Q` in its copy. -/
def Tagged.right (x : X) (hx : x ∈ Q) : Tagged P Q := ⟨(true, x), hx⟩

/-- The copy of `P`. -/
def leftSide (P Q : Set X) : Set (Tagged P Q) := {v | v.1.1 = false}

theorem Tagged.mem_left {v : Tagged P Q} (h : v ∈ leftSide P Q) : v.1.2 ∈ P := by
  obtain ⟨⟨_ | _, x⟩, hx⟩ := v
  · exact hx
  · exact Bool.noConfusion h

theorem Tagged.mem_right {v : Tagged P Q} (h : v ∉ leftSide P Q) : v.1.2 ∈ Q := by
  obtain ⟨⟨_ | _, x⟩, hx⟩ := v
  · exact absurd rfl h
  · exact hx

variable [TopologicalSpace X] [ContinuousConstSMul Γ X]

open Classical in
variable (P Q) in
/-- **The label of the move `s`** (proof of Corollary 8.4): the map `x ↦ s x` from `P ∩ s⁻¹ Q`, in the copy
of `P`, onto `Q ∩ s P`, in the copy of `Q`. -/
noncomputable def pairLabel (s : Γ) : PartialHomeomorph (Tagged P Q) (Tagged P Q) where
  toFun v := if h : s • v.1.2 ∈ Q then Tagged.right _ h else v
  invFun v := if h : s⁻¹ • v.1.2 ∈ P then Tagged.left _ h else v
  source := {v | v ∈ leftSide P Q ∧ s • v.1.2 ∈ Q}
  target := {v | v ∉ leftSide P Q ∧ s⁻¹ • v.1.2 ∈ P}
  map_source' v hv := by
    rw [dif_pos hv.2]
    refine ⟨fun h => Bool.noConfusion h, ?_⟩
    change s⁻¹ • s • v.1.2 ∈ P
    rw [inv_smul_smul]
    exact Tagged.mem_left hv.1
  map_target' v hv := by
    rw [dif_pos hv.2]
    refine ⟨rfl, ?_⟩
    change s • s⁻¹ • v.1.2 ∈ Q
    rw [smul_inv_smul]
    exact Tagged.mem_right hv.1
  left_inv' v hv := by
    have h1 : s⁻¹ • s • v.1.2 ∈ P := by
      rw [inv_smul_smul]
      exact Tagged.mem_left hv.1
    simp only [dif_pos hv.2]
    change (if h : s⁻¹ • s • v.1.2 ∈ P then Tagged.left _ h else _) = v
    rw [dif_pos h1]
    exact Subtype.ext (Prod.ext hv.1.symm (inv_smul_smul s _))
  right_inv' v hv := by
    have h1 : s • s⁻¹ • v.1.2 ∈ Q := by
      rw [smul_inv_smul]
      exact Tagged.mem_right hv.1
    simp only [dif_pos hv.2]
    change (if h : s • s⁻¹ • v.1.2 ∈ Q then Tagged.right _ h else _) = v
    rw [dif_pos h1]
    exact Subtype.ext (Prod.ext (Bool.eq_true_of_not_eq_false hv.1).symm (smul_inv_smul s _))
  continuousOn_toFun := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    have h1 : Continuous fun v : ({v | v ∈ leftSide P Q ∧ s • v.1.2 ∈ Q} : Set (Tagged P Q)) =>
        (Tagged.right (s • v.1.1.2) v.2.2 : Tagged P Q) :=
      (continuous_const.prodMk ((continuous_const_smul s).comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
    exact h1.congr fun v => (dif_pos v.2.2).symm
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    have h1 : Continuous fun v : ({v | v ∉ leftSide P Q ∧ s⁻¹ • v.1.2 ∈ P} : Set (Tagged P Q)) =>
        (Tagged.left (s⁻¹ • v.1.1.2) v.2.2 : Tagged P Q) :=
      (continuous_const.prodMk ((continuous_const_smul s⁻¹).comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
    exact h1.congr fun v => (dif_pos v.2.2).symm

theorem pairLabel_apply {s : Γ} {v : Tagged P Q} (h : s • v.1.2 ∈ Q) :
    pairLabel P Q s v = Tagged.right _ h := dif_pos h

/-- The domains and ranges are clopen, and there are finitely many labels. -/
theorem pairLabel_LS (hP : IsClopen P) (hQ : IsClopen Q) (S₀ : Finset Γ) :
    LS fun s : S₀ => pairLabel P Q (s : Γ) := by
  have hL : IsClopen (leftSide P Q) :=
    (isClopen_discrete {false}).preimage (continuous_fst.comp continuous_subtype_val)
  have hsm : ∀ s : Γ, Continuous fun v : Tagged P Q => s • v.1.2 := fun s =>
    (continuous_const_smul s).comp (continuous_snd.comp continuous_subtype_val)
  have h1 : ∀ s : S₀ × Bool, IsClopen (signedDom (fun s : S₀ => pairLabel P Q (s : Γ)) s) := by
    rintro ⟨s, _ | _⟩
    · exact hL.compl.inter (hP.preimage (hsm _))
    · exact hL.inter (hQ.preimage (hsm _))
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  have h2 : ∀ᶠ u in 𝓝 v, ∀ s, (u ∈ signedDom (fun s : S₀ => pairLabel P Q (s : Γ)) s ↔
      v ∈ signedDom (fun s : S₀ => pairLabel P Q (s : Γ)) s) := by
    rw [Filter.eventually_all]
    intro s
    by_cases hs : v ∈ signedDom (fun s : S₀ => pairLabel P Q (s : Γ)) s
    · filter_upwards [(h1 s).2.mem_nhds hs] with u hu
      exact iff_of_true hu hs
    · filter_upwards [(h1 s).compl.2.mem_nhds hs] with u hu
      exact iff_of_false hu hs
  filter_upwards [h2] with u hu
  exact Set.ext hu

/-- **The strict Hall inequality for the two copies.** The source neighbors include `SE ∩ Q`, and the target
neighbors include `S'F ∩ P`, since the inverses of the moves in `S'` occur on the list. -/
theorem hallMargin_pairLabel {S S' S₀ : Finset Γ} (h1 : Expands S P Q 2) (h2 : Expands S' Q P 2)
    (hS : ∀ s ∈ S, s ∈ S₀) (hS' : ∀ s ∈ S', s⁻¹ ∈ S₀) :
    HallMargin (labelGraph fun s : S₀ => pairLabel P Q (s : Γ)) (leftSide P Q) 1 := by
  classical
  have key : ∀ (E : Finset (Tagged P Q)) (N : Set (Tagged P Q)) (T : Finset Γ) (A B : Set X), N.Finite →
      Expands T A B 2 → (∀ v ∈ E, v.1.2 ∈ A) → (∀ v ∈ E, ∀ w ∈ E, v.1.2 = w.1.2 → v = w) →
      (∀ v ∈ E, ∀ s ∈ T, s • v.1.2 ∈ B → ∃ w ∈ N, w.1.2 = s • v.1.2) →
      (1 + 1) * (E.card : ℝ) ≤ N.ncard := by
    intro E N T A B hN hT hEA hinj hEN
    have h3 := hT (E.image fun v => v.1.2) (hN.toFinset.image fun v => v.1.2)
      (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        exact hEA v hv)
      (fun x hx s hs hB => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨w, hw, e⟩ := hEN v hv s hs hB
        exact Finset.mem_image.2 ⟨w, hN.mem_toFinset.2 hw, e⟩)
    rw [Finset.card_image_of_injOn fun v hv w hw => hinj v hv w hw] at h3
    have h4 := h3.trans Finset.card_image_le
    rw [← Set.ncard_eq_toFinset_card N hN] at h4
    have h5 : (2 : ℝ) * E.card ≤ N.ncard := by exact_mod_cast h4
    linarith
  have hfin : ∀ E : Finset (Tagged P Q),
      {y | ∃ x ∈ E, (labelGraph fun s : S₀ => pairLabel P Q (s : Γ)).Adj x y}.Finite := fun E => by
    have e : {y | ∃ x ∈ E, (labelGraph fun s : S₀ => pairLabel P Q (s : Γ)).Adj x y} =
        ⋃ x ∈ E, {y | (labelGraph fun s : S₀ => pairLabel P Q (s : Γ)).Adj x y} := by
      ext y
      simp
    rw [e]
    refine E.finite_toSet.biUnion fun x _ => ?_
    refine (Set.finite_range fun s : S₀ × Bool => if s.2 then pairLabel P Q (s.1 : Γ) x else
      (pairLabel P Q (s.1 : Γ)).symm x).subset ?_
    rintro w ⟨_, ⟨i, _, rfl⟩ | ⟨i, hw, rfl⟩⟩
    · exact ⟨(i, true), rfl⟩
    · exact ⟨(i, false), (pairLabel P Q (i : Γ)).left_inv hw⟩
  rintro E (hE | hE)
  · refine key E _ S P Q (hfin E) h1 (fun v hv => Tagged.mem_left (hE v hv))
      (fun v hv w hw e => Subtype.ext (Prod.ext ((hE v hv).trans (hE w hw).symm) e))
      fun v hv s hs hQ => ⟨Tagged.right _ hQ, ⟨v, hv, fun e => ?_, Or.inl ⟨⟨s, hS s hs⟩, ⟨hE v hv, hQ⟩,
        pairLabel_apply hQ⟩⟩, rfl⟩
    exact Bool.noConfusion ((congrArg (fun u : Tagged P Q => u.1.1) e).symm.trans (hE v hv))
  · refine key E _ S' Q P (hfin E) h2 (fun v hv => Tagged.mem_right (hE v hv))
      (fun v hv w hw e => Subtype.ext (Prod.ext ((Bool.eq_true_of_not_eq_false (hE v hv)).trans
        (Bool.eq_true_of_not_eq_false (hE w hw)).symm) e))
      fun v hv s hs hP => ?_
    have h3 : s⁻¹ • (Tagged.left (Q := Q) _ hP).1.2 ∈ Q := by
      change s⁻¹ • s • v.1.2 ∈ Q
      rw [inv_smul_smul]
      exact Tagged.mem_right (hE v hv)
    refine ⟨Tagged.left _ hP, ⟨v, hv, fun e => hE v hv (congrArg (fun u : Tagged P Q => u.1.1) e),
      Or.inr ⟨⟨s⁻¹, hS' s hs⟩, ⟨rfl, h3⟩, ?_⟩⟩, rfl⟩
    rw [pairLabel_apply h3]
    exact Subtype.ext (Prod.ext (Bool.eq_true_of_not_eq_false (hE v hv)).symm (inv_smul_smul s _))

end Tagged

/-! ### Corollary 8.4 -/

variable [TopologicalSpace X] [ContinuousConstSMul Γ X]

/-- **From expansion to a clopen equidecomposition**: Theorem A for the two tagged copies. -/
theorem equidecomposable_of_expands [T2Space X] [RegularSpace X] [Countable X] {S S' : Finset Γ}
    {P Q : Set X} (hP : IsClopen P) (hQ : IsClopen Q) (h1 : Expands S P Q 2)
    (h2 : Expands S' Q P 2) : Equidecomposable Γ {E | IsClopen E} P Q := by
  classical
  let S₀ : Finset Γ := S ∪ S'⁻¹
  obtain ⟨R, hR, hleft, hright⟩ := theoremA (A := leftSide P Q) (fun s : S₀ => pairLabel P Q (s : Γ))
    (fun _ _ hv => hv.1) (fun _ _ hv => hv.1) (pairLabel_LS hP hQ S₀) one_pos
    (hallMargin_pairLabel h1 h2 (fun s hs => Finset.mem_union_left _ hs)
      fun s hs => Finset.mem_union_right _ (Finset.inv_mem_inv hs))
  let p : S₀ → Set X := fun s => {x | ∃ hx : x ∈ P, Tagged.left x hx ∈ R s}
  have hp : ∀ s x, x ∈ p s → s.1 • x ∈ Q := fun s x ⟨_, h⟩ => ((hR s).1 h).2
  -- the points that a piece sends to `z`
  have him : ∀ (s : S₀) (z : X), z ∈ (fun x => (s : Γ) • x) '' p s ↔
      ∃ hz : z ∈ Q, Tagged.right z hz ∈ pairLabel P Q (s : Γ) '' R s := by
    intro s z
    constructor
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨((hR s).1 h).2, _, h, pairLabel_apply ((hR s).1 h).2⟩
    · rintro ⟨hz, v, hv, e⟩
      obtain ⟨hv1, hv2⟩ := (hR s).1 hv
      rw [pairLabel_apply hv2] at e
      refine ⟨v.1.2, ⟨Tagged.mem_left hv1, ?_⟩, congrArg (fun u : Tagged P Q => u.1.2) e⟩
      have h3 : Tagged.left v.1.2 (Tagged.mem_left hv1) = v := Subtype.ext (Prod.ext hv1.symm rfl)
      rwa [h3]
  refine Equidecomposable.of_finite p (fun s => (s : Γ)) (fun s => ?_) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · -- clopen in `P`, hence in `X`
    have h3 : IsClopen {x : P | Tagged.left (Q := Q) x.1 x.2 ∈ R s} :=
      (hR s).2.1.preimage ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
    have h4 : p s = Subtype.val '' {x : P | Tagged.left (Q := Q) x.1 x.2 ∈ R s} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨⟨x, hx⟩, h, rfl⟩
      · rintro ⟨⟨x, hx⟩, h, rfl⟩
        exact ⟨hx, h⟩
    rw [h4]
    exact ⟨hP.1.isClosedEmbedding_subtypeVal.isClosedMap _ h3.1,
      hP.2.isOpenEmbedding_subtypeVal.isOpenMap _ h3.2⟩
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨s, h, _⟩ := hleft (Tagged.left x hx) rfl
      exact ⟨s, hx, h⟩
  · intro s t hst
    refine Set.disjoint_left.2 fun x ⟨hx, h⟩ ⟨_, h'⟩ => hst ?_
    exact (hleft (Tagged.left x hx) rfl).unique h h'
  · ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      exact ((him s z).1 hs).1
    · intro hz
      obtain ⟨s, h, _⟩ := hright (Tagged.right z hz) fun h => Bool.noConfusion h
      exact ⟨s, (him s z).2 ⟨hz, h⟩⟩
  · intro s t hst
    refine Set.disjoint_left.2 fun z hz hz' => hst ?_
    obtain ⟨hzQ, h⟩ := (him s z).1 hz
    obtain ⟨_, h'⟩ := (him t z).1 hz'
    exact (hright (Tagged.right z hzQ) fun h => Bool.noConfusion h).unique h h'

/-- **Corollary 8.4.** A group acts by homeomorphisms on a countable regular Hausdorff space. Let `P`
and `Q` be clopen and let `P` be paradoxical. The following are equivalent.

1. `P` and `Q` are equidecomposable.
2. They are equidecomposable with clopen pieces.
3. Each is covered by finitely many translates of the other.

The paper assumes that `P` and `Q` are nonempty. This is not needed. -/
theorem corollary84 [T2Space X] [RegularSpace X] [Countable X] {P Q : Set X} (hP : IsClopen P)
    (hQ : IsClopen Q) (hpar : Paradoxical Γ P) :
    [Equidecomposable Γ Set.univ P Q, Equidecomposable Γ {E | IsClopen E} P Q,
      (∃ T : Finset Γ, P ⊆ ⋃ t ∈ T, (fun x => t • x) '' Q) ∧
        ∃ U : Finset Γ, Q ⊆ ⋃ u ∈ U, (fun x => u • x) '' P].TFAE := by
  classical
  tfae_have 2 → 1 := fun ⟨n, p, g, _, h⟩ => ⟨n, p, g, fun _ => trivial, h⟩
  tfae_have 1 → 3 := by
    rintro ⟨n, p, g, _, ⟨h1, _⟩, h2, _⟩
    refine ⟨⟨Finset.univ.image fun i => (g i)⁻¹, fun x hx => ?_⟩,
      ⟨Finset.univ.image g, fun z hz => ?_⟩⟩
    · rw [← h1] at hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion₂.2 ⟨(g i)⁻¹, Finset.mem_image_of_mem _ (Finset.mem_univ i), g i • x, ?_,
        inv_smul_smul _ _⟩
      rw [← h2]
      exact Set.mem_iUnion.2 ⟨i, x, hi, rfl⟩
    · rw [← h2] at hz
      obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 hz
      refine Set.mem_iUnion₂.2 ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ i), x, ?_, rfl⟩
      rw [← h1]
      exact Set.mem_iUnion.2 ⟨i, hx⟩
  tfae_have 3 → 2 := by
    rintro ⟨⟨T, hT⟩, U, hU⟩
    -- one expansion for both covers
    obtain ⟨B, hB⟩ := hpar.exists_expands (2 * max T.card U.card)
    have hB := hB.mono Nat.lt_two_pow_self.le
    exact equidecomposable_of_expands hP hQ (hB.trans_cover (le_max_left _ _) hT)
      (hB.cover_trans (le_max_right _ _) hU)
  tfae_finish

end Paper1
