import Paper1.Actions
import Paper1.ThreeSheets
import Paper1.WordFamily
import Mathlib.Data.Set.Finite.List

/-!
# Paper 1: from compact slices to a Polish space (Section 6.5)

`ClopenCover Λ θ` collects the data that the text builds from the family of words: a sheet and a clopen set
of the boundary for every index `j`. Distinct points of the set number `j` are not related by group elements
of length at most `θ_j`, and on every sheet the sets cover all translates of the family.
`exists_clopenCover` builds it for any bounds `θ_j`, which may depend on the sheet. In the text a sheet
comes with a number `n`, so that `Λ` is the set of pairs `(n, l)`, and `θ_j = n (j² + 1)`.
`ClopenCover.space` is the space `Y`, and `IsCodedSpace` collects its properties.
`ClopenCover.placed` are the clopen sets on the sheets.
-/

namespace Paper1

open Topology

/-- An invariant subspace inherits the action by homeomorphisms. -/
instance {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [ContinuousConstSMul Γ X]
    (Y : SubMulAction Γ X) : ContinuousConstSMul Γ Y :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

/-- There are finitely many group elements of bounded length. -/
theorem finite_norm_le (n : ℕ) : {g : FreeGroup Bool | g.norm ≤ n}.Finite :=
  (List.finite_length_le Letter n).preimage FreeGroup.toWord_injective.injOn

/-- **Clopen neighborhoods of a compact set** (Section 6.5). If finitely many group elements move a compact
set off itself, they also move a clopen neighborhood off itself. -/
theorem exists_isClopen_moved {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [ContinuousConstSMul Γ X] {A : Set Γ} (hA : A.Finite) {D : Set X}
    (hD : IsCompact D) (h : ∀ g ∈ A, ∀ x ∈ D, g • x ∉ D) :
    ∃ U, IsClopen U ∧ D ⊆ U ∧ ∀ g ∈ A, ∀ x ∈ U, g • x ∉ U := by
  have h1 : ∀ g : Γ, ∃ B : Set X, IsClopen B ∧ (g ∈ A → D ⊆ B ∧ ∀ x ∈ D, g • x ∉ B) := by
    intro g
    by_cases hg : g ∈ A
    · have h2 : IsOpen ((fun x : X => g • x) '' D)ᶜ :=
        (hD.image (continuous_const_smul g)).isClosed.isOpen_compl
      obtain ⟨B, hB, h3, h4⟩ := Act.exists_isClopen_between hD h2 fun x hx => by
        rintro ⟨y, hy, rfl⟩
        exact h g hg y hy hx
      exact ⟨B, hB, fun _ => ⟨h3, fun x hx hxB => h4 hxB ⟨x, hx, rfl⟩⟩⟩
    · exact ⟨∅, isClopen_empty, fun h2 => absurd h2 hg⟩
  choose B hB hDB using h1
  refine ⟨⋂ g ∈ A, (B g ∩ (fun x => g • x) ⁻¹' (B g)ᶜ), ?_, ?_, ?_⟩
  · exact hA.isClopen_biInter fun g _ =>
      (hB g).inter ((hB g).compl.preimage (continuous_const_smul g))
  · intro x hx
    exact Set.mem_iInter₂.2 fun g hg => ⟨(hDB g hg).1 hx, (hDB g hg).2 x hx⟩
  · intro g hg x hx hgx
    exact (Set.mem_iInter₂.1 hx g hg).2 (Set.mem_iInter₂.1 hgx g hg).1

/-- **The slice with the index `j`** (Section 6.5). For `2^i ≤ j < 2^(i+1)` it consists of the sequences
whose first `i` bits are the last `i` binary digits of `j`. -/
def slice (j : ℕ) : Set (ℕ → Bool) := {α | ∀ k < Nat.log 2 j, α k = j.testBit k}

theorem isCompact_slice (j : ℕ) : IsCompact (slice j) := by
  have e : slice j = ⋂ k, ⋂ (_ : k < Nat.log 2 j), {α | α k = j.testBit k} := by
    ext α
    simp [slice]
  have h : IsClosed (slice j) := by
    rw [e]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) continuous_const
  exact h.isCompact

/-- The slices with `2^i ≤ j < 2^(i+1)` cover all binary sequences. -/
theorem exists_mem_slice (i : ℕ) (α : ℕ → Bool) : ∃ j, 1 ≤ j ∧ Nat.log 2 j = i ∧ α ∈ slice j := by
  have h1 : Nat.ofBits (fun k : Fin i => α k) < 2 ^ i := Nat.ofBits_lt_two_pow _
  have h2 : Nat.log 2 (2 ^ i + Nat.ofBits (fun k : Fin i => α k)) = i :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)
  refine ⟨2 ^ i + Nat.ofBits (fun k : Fin i => α k), ?_, h2, fun k hk => ?_⟩
  · have h3 : 0 < 2 ^ i := by positivity
    omega
  · rw [h2] at hk
    rw [Nat.testBit_two_pow_add_gt hk, Nat.testBit_ofBits_lt _ _ hk]

/-- **The clopen cover of Section 6.5.** For every index `j ≥ 1` there are a sheet `l` and a clopen set of the
boundary. Group elements of length at most `θ l j` move this set off itself, except for the identity. On
each sheet the sets cover all translates of the family of words. -/
structure ClopenCover (Λ : Type*) (θ : Λ → ℕ → ℕ) where
  /-- The family of words `w(α)`. -/
  words : WordFamily
  /-- The sheet with the index `j`. -/
  sheet : ℕ → Λ
  /-- The clopen set `U_j`. -/
  nbhd : ℕ → Set Boundary
  isClopen : ∀ j, IsClopen (nbhd j)
  separated : ∀ j (g : FreeGroup Bool), g ≠ 1 → g.norm ≤ θ (sheet j) j →
    ∀ x ∈ nbhd j, g • x ∉ nbhd j
  covers : ∀ (l : Λ) (g : FreeGroup Bool) α, ∃ j, 1 ≤ j ∧ sheet j = l ∧ g • words.word α ∈ nbhd j

/-- **The construction of Section 6.5** works for any bounds and for countably many sheets. -/
theorem exists_clopenCover (Λ : Type*) [Countable Λ] [Nonempty Λ] (θ : Λ → ℕ → ℕ) :
    Nonempty (ClopenCover Λ θ) := by
  haveI : Countable (FreeGroup Bool) := FreeGroup.toWord_injective.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (Λ × FreeGroup Bool)
  -- the pair number `i` has the indices `2^i ≤ j < 2^(i+1)`
  obtain ⟨F, hF⟩ := exists_wordFamily fun i =>
    (e i).2.norm + (Finset.range (2 ^ (i + 1))).sup (θ (e i).1) / 2 + 1
  let l : ℕ → Λ := fun j => (e (Nat.log 2 j)).1
  let g : ℕ → FreeGroup Bool := fun j => (e (Nat.log 2 j)).2
  let D : ℕ → Set Boundary := fun j => (fun α => g j • F.word α) '' slice j
  have hD : ∀ j, IsCompact (D j) := fun j =>
    (isCompact_slice j).image ((continuous_const_smul (g j)).comp F.continuous_word)
  have hsep : ∀ j, ∀ h ∈ {h : FreeGroup Bool | h ≠ 1 ∧ h.norm ≤ θ (l j) j},
      ∀ x ∈ D j, h • x ∉ D j := by
    rintro j h ⟨h1, h2⟩ _ ⟨α, hα, rfl⟩ ⟨β, hβ, h3⟩
    have h3 : g j • F.word β = h • g j • F.word α := h3
    have h4 : ((g j)⁻¹ * h * g j) • F.word α = F.word β := by
      rw [mul_smul, mul_smul, ← h3, inv_smul_smul]
    have h5 : α ≠ β := by
      rintro rfl
      have h6 := WordFamily.eq_one_of_smul_eq h4
      exact h1 (by rwa [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel] at h6)
    have h6 := WordFamily.two_mul_le_norm (i := Nat.log 2 j) h4 h5 fun k hk =>
      (hα k hk).trans (hβ k hk).symm
    have h7 : ((g j)⁻¹ * h * g j).norm ≤ (g j).norm + h.norm + (g j).norm := by
      refine (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq]
    have h8 : (g j).norm + (Finset.range (2 ^ (Nat.log 2 j + 1))).sup (θ (l j)) / 2 + 1 ≤
        F.pos (Nat.log 2 j) := hF (Nat.log 2 j)
    have h9 : θ (l j) j ≤ (Finset.range (2 ^ (Nat.log 2 j + 1))).sup (θ (l j)) :=
      Finset.le_sup (Finset.mem_range.2 (Nat.lt_pow_succ_log_self Nat.one_lt_two j))
    omega
  have hfin : ∀ j, {h : FreeGroup Bool | h ≠ 1 ∧ h.norm ≤ θ (l j) j}.Finite := fun j =>
    (finite_norm_le (θ (l j) j)).subset fun h hh => hh.2
  choose U hU hDU hUsep using fun j => exists_isClopen_moved (hfin j) (hD j) (hsep j)
  refine ⟨⟨F, l, U, hU, fun j h h1 h2 => hUsep j h ⟨h1, h2⟩, fun l' u α => ?_⟩⟩
  obtain ⟨i, hi⟩ := he (l', u)
  obtain ⟨j, h1, h2, h3⟩ := exists_mem_slice i α
  refine ⟨j, h1, ?_, hDU j ⟨α, h3, ?_⟩⟩
  · change (e (Nat.log 2 j)).1 = l'
    rw [h2, hi]
  · change (e (Nat.log 2 j)).2 • F.word α = u • F.word α
    rw [h2, hi]

namespace ClopenCover

variable {Λ : Type*} {θ : Λ → ℕ → ℕ} (C : ClopenCover Λ θ)

/-- **The space `Y` of Section 6.5.** A point belongs to `Y` if no group element except the identity fixes
it, and if on every sheet its whole orbit is covered by the clopen sets with this sheet. -/
def space : SubMulAction (FreeGroup Bool) Boundary where
  carrier := {y | (∀ g : FreeGroup Bool, g • y = y → g = 1) ∧
    ∀ (g : FreeGroup Bool) (l : Λ), ∃ j, 1 ≤ j ∧ C.sheet j = l ∧ g • y ∈ C.nbhd j}
  smul_mem' := by
    rintro u y ⟨h1, h2⟩
    refine ⟨fun g hg => ?_, fun g l => ?_⟩
    · have h3 : (u⁻¹ * g * u) • y = y := by
        rw [mul_smul, mul_smul, hg, inv_smul_smul]
      have h4 := h1 _ h3
      rwa [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel] at h4
    · rw [← mul_smul]
      exact h2 (g * u) l

theorem mem_space {y : Boundary} : y ∈ C.space ↔ (∀ g : FreeGroup Bool, g • y = y → g = 1) ∧
    ∀ (g : FreeGroup Bool) (l : Λ), ∃ j, 1 ≤ j ∧ C.sheet j = l ∧ g • y ∈ C.nbhd j := Iff.rfl

/-- **`Y` is a `G_δ` in the boundary** (Section 6.5). -/
theorem isGδ_space [Countable Λ] : IsGδ (C.space : Set Boundary) := by
  haveI : Countable (FreeGroup Bool) := FreeGroup.toWord_injective.countable
  have e : (C.space : Set Boundary) =
      (⋂ g : FreeGroup Bool, ⋂ _ : g ≠ 1, {y : Boundary | g • y ≠ y}) ∩
        ⋂ p : FreeGroup Bool × Λ, ⋃ j, ⋃ _ : 1 ≤ j ∧ C.sheet j = p.2,
          (fun y : Boundary => p.1 • y) ⁻¹' C.nbhd j := by
    ext y
    rw [SetLike.mem_coe, mem_space]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_preimage,
      Prod.forall, exists_prop, and_assoc]
    exact and_congr_left fun _ => forall_congr' fun g =>
      ⟨fun h h1 h2 => h1 (h h2), fun h h1 => by_contra fun h2 => h h2 h1⟩
  rw [e]
  refine IsGδ.inter ?_ ?_
  · exact IsGδ.iInter fun g => IsGδ.iInter_of_isOpen fun _ =>
      isOpen_ne_fun (continuous_const_smul g) continuous_id
  · exact IsGδ.iInter_of_isOpen fun p => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      (C.isClopen j).2.preimage (continuous_const_smul p.1)

instance [Countable Λ] : PolishSpace C.space := C.isGδ_space.polishSpace

/-- **The action on `Y` is free** (Section 6.5). -/
theorem isFreeAction : IsFreeAction (FreeGroup Bool) C.space := fun g y h =>
  y.2.1 g (congrArg Subtype.val h)

/-- **`Y` contains all words of the family**, and so all their translates (Section 6.5). -/
theorem word_mem (α : ℕ → Bool) : C.words.word α ∈ C.space :=
  ⟨fun _ h => WordFamily.eq_one_of_smul_eq h, fun g l => C.covers l g α⟩

/-- The words as points of `Y`. -/
def point (α : ℕ → Bool) : C.space := ⟨C.words.word α, C.word_mem α⟩

/-- **The compact set `K`** is a copy of the space of binary sequences (Section 6.5). -/
theorem isClosedEmbedding_point : IsClosedEmbedding C.point :=
  (C.words.continuous_word.subtype_mk C.word_mem).isClosedEmbedding fun _ _ h =>
    WordFamily.word_injective (congrArg Subtype.val h)

/-- Two sequences give points of one orbit exactly when they agree eventually. -/
theorem orbit_iff {α β : ℕ → Bool} : (∃ g : FreeGroup Bool, g • C.point α = C.point β) ↔
    ∃ n, ∀ k, n ≤ k → α k = β k := by
  rw [← WordFamily.orbit_iff (F := C.words)]
  exact exists_congr fun g => Subtype.ext_iff

/-- **Every orbit in `Y` is dense in `Y`** (Section 6.5). -/
theorem dense_orbit (y : C.space) : Dense (MulAction.orbit (FreeGroup Bool) y) := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨_, h1, g, rfl⟩ := (Boundary.dense_orbit (y : Boundary)).inter_open_nonempty V hV ⟨x, hx⟩
  exact ⟨g • y, h1, ⟨g, rfl⟩⟩

end ClopenCover

/-- **The properties of the space `Y` in Section 6.5.** It is an invariant `G_δ` subspace of the boundary, so
it is Polish. The action on `Y` is free, and every orbit is dense in `Y`. A closed copy of the space of
binary sequences lies in `Y`, and two sequences lie in one orbit exactly when they agree eventually. -/
structure IsCodedSpace (Y : SubMulAction (FreeGroup Bool) Boundary) : Prop where
  isGδ : IsGδ (Y : Set Boundary)
  isFreeAction : IsFreeAction (FreeGroup Bool) Y
  dense_orbit : ∀ y : Y, Dense (MulAction.orbit (FreeGroup Bool) y)
  sequences : ∃ w : (ℕ → Bool) → Y, IsClosedEmbedding w ∧
    ∀ α β, (∃ g : FreeGroup Bool, g • w α = w β) ↔ ∃ n, ∀ k, n ≤ k → α k = β k

namespace ClopenCover

variable {Λ : Type*} {θ : Λ → ℕ → ℕ} (C : ClopenCover Λ θ)

theorem isCodedSpace [Countable Λ] : IsCodedSpace C.space :=
  ⟨C.isGδ_space, C.isFreeAction, C.dense_orbit, C.point, C.isClosedEmbedding_point,
    fun _ _ => C.orbit_iff⟩

/-! ### The sets on the sheets -/

section Placed

variable {Λ₀ : Type*} (c : Λ₀ → Λ)

/-- **The sets `K_j`** of Section 6.5: the set `U_j ∩ Y` on the sheet with the index `j`. The sheets of the
graph are named by the map `c`. -/
def placed (j : ℕ) : Set (Λ₀ × C.space) := {p | C.sheet j = c p.1 ∧ (p.2 : Boundary) ∈ C.nbhd j}

theorem isClopen_placed [TopologicalSpace Λ₀] [DiscreteTopology Λ₀] (j : ℕ) :
    IsClopen (C.placed c j) :=
  ((isClopen_discrete {l | C.sheet j = c l}).preimage continuous_fst).inter
    ((C.isClopen j).preimage (continuous_subtype_val.comp continuous_snd))

/-- These sets cover all the sheets. -/
theorem iUnion_placed : ⋃ j, C.placed c (j + 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨a, y⟩ => ?_
  obtain ⟨j, hj, h1, h2⟩ := y.2.2 1 (c a)
  rw [one_smul] at h2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact Set.mem_iUnion.2 ⟨i, h1, h2⟩

variable {c}

/-- **Separation** (Section 6.5). Let every edge of a graph on the sheets move the point of `Y` by a group
element of length at most `r`. If `r n ≤ θ_j`, then two different points of one `K_j` have distance greater
than `n` in the graph. -/
theorem placed_separated (hc : Function.Injective c) {G : SimpleGraph (Λ₀ × C.space)} {r : ℕ}
    (hG : ∀ p q, G.Adj p q → ∃ g : FreeGroup Bool, g.norm ≤ r ∧ g • p.2 = q.2) {j n : ℕ}
    (hn : r * n ≤ θ (C.sheet j) j) :
    ∀ x ∈ C.placed c j, ∀ y ∈ C.placed c j, x ≠ y → (n : ℕ∞) < G.edist x y := by
  rintro ⟨a, x⟩ ⟨h1, h2⟩ ⟨b, y⟩ ⟨h3, h4⟩ hne
  by_contra h
  obtain ⟨g, h5, h6⟩ := exists_smul_of_edist hG (not_lt.1 h)
  have h6 : g • x = y := h6
  have h7 : a = b := hc (h1.symm.trans h3)
  have h8 : g ≠ 1 := by
    rintro rfl
    rw [one_smul] at h6
    exact hne (Prod.ext h7 h6)
  refine C.separated j g h8 (h5.trans hn) x h2 ?_
  have h9 : g • (x : Boundary) = y := congrArg Subtype.val h6
  rw [h9]
  exact h4

end Placed

end ClopenCover

end Paper1
