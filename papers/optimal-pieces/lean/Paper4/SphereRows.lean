import Paper4.RationalSpheres
import Paper4.GoodDirections
import Paper4.FewMotions

/-!
# Paper 4: two motions are not enough on a sphere (Section 12.2, Lemma 16, and the lower bounds in Theorem 17)

The lower bounds are proved for disjoint relatively open subsets of a part `X` of the sphere. In Theorem 17 the set `X` consists of the
rational points. For real spheres `X` is the whole sphere, and the open sets replace pieces with the property of Baire.
-/

namespace Paper4

open Metric Topology Set Module

section TwoMotions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 16 (two motions do not cover a sphere).** Let `P₁`, `P₂` and `Y` be disjoint subsets of `X`, a subset of a sphere about zero,
such that `P₂` and `Y` are relatively open in `X` and `Y` is not empty. Then the images of `P₁` and `P₂` under two isometries that
fix zero are not dense in the sphere together. For otherwise `k = g₂⁻¹ g₁` moves the points of `Y` into the closure of `P₂` and this
closure into itself, although every point has to return close to itself. -/
theorem lemma16 {r : ℝ} {X P₁ P₂ Y : Set E} (hX : X ⊆ sphere 0 r) (hP₁ : P₁ ⊆ X) (hP₂ : ∃ O, IsOpen O ∧ O ∩ X = P₂)
    (hY : ∃ O, IsOpen O ∧ O ∩ X = Y) (hne : Y.Nonempty) (h12 : Disjoint P₁ P₂) (h1 : Disjoint P₁ Y) (h2 : Disjoint P₂ Y)
    (g₁ g₂ : E ≃ₗᵢ[ℝ] E) : ¬sphere (0 : E) r ⊆ closure (g₁ '' P₁ ∪ g₂ '' P₂) := by
  intro hcov
  obtain ⟨O', hO', rfl⟩ := hP₂
  obtain ⟨O, hO, rfl⟩ := hY
  obtain ⟨z, hz⟩ := hne
  -- the open sets contain no point of `P₁`, so they are disjoint from its closure
  have hmiss : ∀ x ∈ O ∪ O', x ∉ closure P₁ := by
    intro x hx hx'
    obtain ⟨y, hy, hyP⟩ := mem_closure_iff.1 hx' _ (hO.union hO') hx
    rcases hy with hy | hy
    · exact disjoint_left.1 h1 hyP ⟨hy, hP₁ hyP⟩
    · exact disjoint_left.1 h12 hyP ⟨hy, hP₁ hyP⟩
  have himage : ∀ (g : E ≃ₗᵢ[ℝ] E) (P : Set E), closure (g '' P) = g '' closure P := fun g P =>
    (g.toHomeomorph.image_closure P).symm
  set k : E ≃ₗᵢ[ℝ] E := g₂⁻¹ * g₁ with hk
  -- so `k` moves their points into the closure of `P₂`
  have hmove : ∀ x ∈ sphere (0 : E) r, x ∈ O ∪ O' → k x ∈ closure (O' ∩ X) := by
    intro x hx hxO
    have h3 : g₁ x ∈ closure (g₁ '' P₁ ∪ g₂ '' (O' ∩ X)) := hcov (by
      rw [mem_sphere_zero_iff_norm] at hx ⊢
      rw [g₁.norm_map, hx])
    rw [closure_union, himage, himage] at h3
    rcases h3 with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · rw [g₁.injective e] at hy
      exact absurd hy (hmiss x hxO)
    · have h4 : k x = y := by
        change g₂.symm (g₁ x) = y
        rw [← e, g₂.symm_apply_apply]
      rwa [h4]
  have hmaps : MapsTo k (closure (O' ∩ X)) (closure (O' ∩ X)) := by
    have h3 : MapsTo k (O' ∩ X) (closure (O' ∩ X)) := fun x hx => hmove x (hX hx.2) (Or.inr hx.1)
    have h4 := h3.closure k.continuous
    rwa [closure_closure] at h4
  have hall : ∀ i : ℕ, (k ^ (i + 1)) z ∈ closure (O' ∩ X) := by
    intro i
    induction i with
    | zero => rw [zero_add, pow_one]; exact hmove z (hX hz.2) (Or.inl hz.1)
    | succ i ih =>
      have h4 : (k ^ (i + 1 + 1)) z = k ((k ^ (i + 1)) z) := by
        rw [pow_succ' k (i + 1)]
        rfl
      rw [h4]
      exact hmaps ih
  -- but `z` returns
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z hz.1
  obtain ⟨i, hi, hi'⟩ := exists_return k z 1 hε
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h4 : (k ^ (i + 1)) z ∈ O := hball (by rwa [mem_ball_iff_norm])
  obtain ⟨y, hy, hyP⟩ := mem_closure_iff.1 (hall i) O hO h4
  exact disjoint_left.1 h2 hyP ⟨hy, hyP.2⟩

end TwoMotions

/-- **Rows on a sphere.** Disjoint relatively open sets in a part `X` of the sphere of radius `r`, such that the points that lie in an image
for every copy are dense in the sphere. -/
structure SphereRows {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) (X : Set E) (row : ι → J)
    (s : ι → E ≃ₗᵢ[ℝ] E) (P : ι → Set E) : Prop where
  subset : X ⊆ sphere 0 r
  isOpen : ∀ i, ∃ O, IsOpen O ∧ O ∩ X = P i
  disjoint : ∀ x i i', x ∈ P i → x ∈ P i' → i = i'
  dense : sphere 0 r ⊆ closure {y | ∀ j, ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ P i}

namespace SphereRows

variable {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} {X : Set E} {row : ι → J}
  {s : ι → E ≃ₗᵢ[ℝ] E} {P : ι → Set E}

theorem piece_subset (h : SphereRows r X row s P) (i : ι) : P i ⊆ X := by
  obtain ⟨O, -, hO⟩ := h.isOpen i
  rw [← hO]
  exact inter_subset_right

/-- The union of some of the pieces is relatively open. -/
theorem isOpen_union (h : SphereRows r X row s P) (I : Set ι) : ∃ O, IsOpen O ∧ O ∩ X = {x | ∃ i ∈ I, x ∈ P i} := by
  choose O hO hO' using h.isOpen
  refine ⟨⋃ i ∈ I, O i, isOpen_biUnion fun i _ => hO i, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, h3⟩ := mem_iUnion₂.1 h1
    exact ⟨i, hi, by rw [← hO' i]; exact ⟨h3, h2⟩⟩
  · rintro ⟨i, hi, h1⟩
    rw [← hO' i] at h1
    exact ⟨mem_iUnion₂.2 ⟨i, hi, h1.1⟩, h1.2⟩

theorem disjoint_union (h : SphereRows r X row s P) {I I' : Set ι} (hI : ∀ i ∈ I, i ∉ I') :
    Disjoint {x | ∃ i ∈ I, x ∈ P i} {x | ∃ i ∈ I', x ∈ P i} := by
  rw [disjoint_left]
  rintro x ⟨i, hi, hx⟩ ⟨i', hi', hx'⟩
  rw [h.disjoint x i i' hx hx'] at hi
  exact hI i' hi hi'

theorem exists_point (h : SphereRows r X row s P) (hne : (sphere (0 : E) r).Nonempty) :
    ∃ y, ∀ j, ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ P i := closure_nonempty_iff.1 (hne.mono h.dense)

variable [FiniteDimensional ℝ E]

/-- **Lemma 16 for groups of pieces.** Let `I₁`, `I₂` and `I₃` be disjoint sets of numbers, and let one of the pieces with a number in `I₃`
be nonempty. Move the pieces with numbers in `I₁` by one motion and those with numbers in `I₂` by one motion. Then some point that lies in
an image for every copy is missed. -/
theorem exists_missed (h : SphereRows r X row s P) {I₁ I₂ I₃ : Set ι} (h12 : ∀ i ∈ I₁, i ∉ I₂) (h13 : ∀ i ∈ I₁, i ∉ I₃)
    (h23 : ∀ i ∈ I₂, i ∉ I₃) (hne : ∃ i ∈ I₃, (P i).Nonempty) (g₁ g₂ : E ≃ₗᵢ[ℝ] E)
    (hcov : ∀ y, (∀ j, ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ P i) → (∃ i ∈ I₁, g₁⁻¹ • y ∈ P i) ∨ ∃ i ∈ I₂, g₂⁻¹ • y ∈ P i) : False := by
  obtain ⟨k, hk, x, hx⟩ := hne
  refine lemma16 h.subset (P₁ := {x | ∃ i ∈ I₁, x ∈ P i}) (P₂ := {x | ∃ i ∈ I₂, x ∈ P i}) (Y := {x | ∃ i ∈ I₃, x ∈ P i}) ?_
    (h.isOpen_union I₂) (h.isOpen_union I₃) ⟨x, k, hk, hx⟩ (h.disjoint_union h12) (h.disjoint_union h13) (h.disjoint_union h23)
    g₁ g₂ (h.dense.trans (closure_mono fun y hy => ?_))
  · rintro x ⟨i, -, hx⟩
    exact h.piece_subset i hx
  · have h1 : ∀ g : E ≃ₗᵢ[ℝ] E, g (g⁻¹ • y) = y := fun g => smul_inv_smul g y
    exact (hcov y hy).imp (fun h2 => ⟨_, h2, h1 g₁⟩) fun h2 => ⟨_, h2, h1 g₂⟩

/-- **At least three pieces in every copy.** -/
theorem three_le (h : SphereRows r X row s P) (hne : (sphere (0 : E) r).Nonempty) [Finite ι] [Nontrivial J] (j : J) :
    3 ≤ Nat.card {i // row i = j ∧ (P i).Nonempty} := by
  by_contra hcard
  obtain ⟨y₀, hy₀⟩ := h.exists_point hne
  set T : Set ι := {i | row i = j ∧ (P i).Nonempty} with hT
  have hTcard : T.ncard < 3 := by
    rw [← Nat.card_coe_set_eq]
    exact not_le.1 hcard
  obtain ⟨i₁, hi₁, hi₁'⟩ := hy₀ j
  have h1 : i₁ ∈ T := ⟨hi₁, _, hi₁'⟩
  -- besides `i₁` there is at most one more piece of this copy
  have h2 : (T \ {i₁}).ncard ≤ 1 := by
    have h3 := ncard_diff_singleton_add_one h1 (toFinite T)
    omega
  rw [ncard_le_one (toFinite _)] at h2
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, ∀ i ∈ T \ {i₁}, s i = g₂ := by
    rcases (T \ {i₁}).eq_empty_or_nonempty with h0 | ⟨i₂, hi₂⟩
    · exact ⟨1, fun i hi => by rw [h0] at hi; exact hi.elim⟩
    · exact ⟨s i₂, fun i hi => by rw [h2 i hi i₂ hi₂]⟩
  -- the pieces of the other copies take the place of `Y`
  obtain ⟨j', hj'⟩ := exists_ne j
  obtain ⟨k, hk, hk'⟩ := hy₀ j'
  refine h.exists_missed (I₁ := {i₁}) (I₂ := T \ {i₁}) (I₃ := {i | row i ≠ j}) ?_ ?_ ?_ ⟨k, by rw [mem_setOf_eq, hk]; exact hj', _, hk'⟩
    (s i₁) g₂ fun y hy => ?_
  · rintro i hi ⟨-, hi'⟩
    exact hi' hi
  · rintro i rfl hi'
    exact hi' hi₁
  · rintro i ⟨hi, -⟩ hi'
    exact hi' hi.1
  · obtain ⟨i, hi, hi'⟩ := hy j
    by_cases h3 : i = i₁
    · exact Or.inl ⟨i₁, rfl, by rw [← h3]; exact hi'⟩
    · have h4 : i ∈ T \ {i₁} := ⟨⟨hi, _, hi'⟩, h3⟩
      exact Or.inr ⟨i, h4, by rw [← hg₂ i h4]; exact hi'⟩

/-- **At least `m + 2` different motions** are used for `m ≥ 2` copies. Only the motions of nonempty pieces are counted. -/
theorem card_motions (h : SphereRows r X row s P) (hne : (sphere (0 : E) r).Nonempty) [Finite ι] [Finite J] [Nontrivial J] :
    Nat.card J + 2 ≤ (s '' {i | (P i).Nonempty}).ncard := by
  classical
  by_contra hlt
  set R : Set (E ≃ₗᵢ[ℝ] E) := s '' {i | (P i).Nonempty} with hR
  have hfin : R.Finite := (toFinite _).image s
  let G : E → Set (E ≃ₗᵢ[ℝ] E) := fun y => {g | g⁻¹ • y ∈ movedBy s P g}
  have hGs : ∀ y, G y ⊆ R := by
    rintro y g ⟨i, hi, hi'⟩
    exact ⟨i, ⟨_, hi'⟩, hi⟩
  -- every point that lies in an image for every copy belongs to at least `m` of the sets `g • M g`
  have hG : ∀ y, (∀ j, ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ P i) → Nat.card J ≤ (G y).ncard := fun y hy =>
    card_le_ncard_movedBy h.disjoint hy
  -- so it lies outside at most one of them
  have htwo : ∀ y, (∀ j, ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ P i) → ∀ g ∈ R, ∀ g' ∈ R, g ≠ g' → g ∈ G y ∨ g' ∈ G y := by
    intro y hy g hg g' hg' hgg'
    by_contra hno
    push Not at hno
    have h1 : insert g (insert g' (G y)) ⊆ R := insert_subset hg (insert_subset hg' (hGs y))
    have h2 := ncard_le_ncard h1 hfin
    have hGf : (G y).Finite := hfin.subset (hGs y)
    rw [ncard_insert_of_notMem (by
      rintro (h3 | h3)
      · exact hgg' h3
      · exact hno.1 h3) (hGf.insert _), ncard_insert_of_notMem hno.2 hGf] at h2
    have h3 := hG y hy
    omega
  obtain ⟨y₀, hy₀⟩ := h.exists_point hne
  have hJ : 2 ≤ Nat.card J := Finite.one_lt_card
  have hcard : 1 < R.ncard := (hJ.trans (hG y₀ hy₀)).trans (ncard_le_ncard (hGs y₀) hfin)
  obtain ⟨g, hg, g', hg', hgg'⟩ := (one_lt_ncard hfin).1 hcard
  by_cases hthree : ∃ g'' ∈ R, g'' ≠ g ∧ g'' ≠ g'
  · -- a third motion
    obtain ⟨_, ⟨k, hk, rfl⟩, h1, h2⟩ := hthree
    refine h.exists_missed (I₁ := {i | s i = g}) (I₂ := {i | s i = g'}) (I₃ := {i | s i = s k}) ?_ ?_ ?_ ⟨k, rfl, hk⟩ g g'
      fun y hy => htwo y hy g hg g' hg' hgg'
    · exact fun i hi hi' => hgg' (hi.symm.trans hi')
    · exact fun i hi hi' => h1 (hi'.symm.trans hi)
    · exact fun i hi hi' => h2 (hi'.symm.trans hi)
  · -- only two motions, and each of them reaches all these points
    push Not at hthree
    have h1 : R ⊆ {g, g'} := fun a ha => by
      by_cases h2 : a = g
      · exact Or.inl h2
      · exact Or.inr (hthree a ha h2)
    have h2 : R.ncard ≤ 2 := by
      refine (ncard_le_ncard h1 (toFinite _)).trans ((ncard_insert_le _ _).trans ?_)
      rw [ncard_singleton]
    obtain ⟨k, hk, hk'⟩ := hg'
    refine h.exists_missed (I₁ := ∅) (I₂ := {i | s i = g}) (I₃ := {i | s i = g'}) (fun i hi => absurd hi (notMem_empty i))
      (fun i hi => absurd hi (notMem_empty i)) (fun i hi hi' => hgg' (hi.symm.trans hi')) ⟨k, hk', hk⟩ 1 g fun y hy => ?_
    have h3 : G y = R := eq_of_subset_of_ncard_le (hGs y) (h2.trans (hJ.trans (hG y hy))) hfin
    have h4 : g ∈ G y := by rw [h3]; exact hg
    exact Or.inr h4

end SphereRows

end Paper4
