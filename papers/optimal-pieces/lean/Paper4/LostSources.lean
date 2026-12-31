import Paper4.RotationRows
import Paper4.Matching

/-!
# Paper 4: targets that have lost a source (Section 5.6, Lemma 7 (b), and Section 6.1)

Some sources are reserved for other purposes. They form a set `A`. A target of a row of three rotations is *special*
if one of its three sources lies in `A`. Suppose that products of at most four rotations of these rows and their inverses never
move a point of `A` into `A`, except for the identity. Then a special target keeps two sources, and different special targets
have different sources.
-/

namespace Paper4

open MulAction FreeGroup
open scoped Pointwise

variable {J X : Type*}

section Short

/-- The letters and their inverses, together with the empty word. -/
def letters (J : Type*) : Set (Rot J) := {g | g = 1 ∨ ∃ o, g = of o ∨ g = (of o)⁻¹}

/-- The products of at most `N` letters. -/
def words (J : Type*) (N : ℕ) : Set (Rot J) := letters J ^ N

theorem one_mem_letters : (1 : Rot J) ∈ letters J := Or.inl rfl

theorem finite_words [Finite J] (N : ℕ) : (words J N).Finite := by
  have h0 : (letters J).Finite := by
    refine ((Set.finite_singleton (1 : Rot J)).union ((Set.finite_range fun o => (of o : Rot J)).union
      (Set.finite_range fun o => (of o : Rot J)⁻¹))).subset ?_
    rintro g (rfl | ⟨o, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨o, rfl⟩)
    · exact Or.inr (Or.inr ⟨o, rfl⟩)
  induction N with
  | zero => rw [words, pow_zero]; exact Set.finite_one
  | succ N ih => rw [words, pow_succ]; exact Set.Finite.mul ih h0

theorem words_mono {N N' : ℕ} (h : N ≤ N') : words J N ⊆ words J N' :=
  Set.pow_subset_pow_right one_mem_letters h

theorem mul_mem_words {N N' : ℕ} {g g' : Rot J} (h : g ∈ words J N) (h' : g' ∈ words J N') :
    g * g' ∈ words J (N + N') := by
  rw [words, pow_add]
  exact Set.mul_mem_mul h h'

theorem rot_mem_words (j : J) (i : Fin 3) : rot j i ∈ words J 1 := by
  rw [words, pow_one]
  exact Or.inr ⟨_, Or.inl rfl⟩

theorem rot_inv_mem_words (j : J) (i : Fin 3) : (rot j i)⁻¹ ∈ words J 1 := by
  rw [words, pow_one]
  exact Or.inr ⟨_, Or.inr rfl⟩

theorem zpow_mem_words {n : ℤ} {N : ℕ} (h : n.natAbs ≤ N) : rotB J ^ n ∈ words J N := by
  refine words_mono h ?_
  have h1 : rotB J ∈ letters J := Or.inr ⟨_, Or.inl rfl⟩
  have h2 : (rotB J)⁻¹ ∈ letters J := Or.inr ⟨_, Or.inr rfl⟩
  rcases Int.natAbs_eq n with h3 | h3
  · rw [h3, zpow_natCast, Int.natAbs_natCast]
    exact Set.pow_mem_pow h1
  · rw [h3, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]
    exact Set.pow_mem_pow h2

theorem quot_mem_words (j : J) (k i : Fin 3) : (rot j k)⁻¹ * rot j i ∈ words J 2 :=
  mul_mem_words (rot_inv_mem_words j k) (rot_mem_words j i)

theorem quot_inv_mem_words (j : J) (k i : Fin 3) : ((rot j k)⁻¹ * rot j i)⁻¹ ∈ words J 2 := by
  rw [mul_inv_rev, inv_inv]
  exact quot_mem_words j i k

theorem rotB_zpow_eq_one {n : ℤ} (h : rotB J ^ n = 1) : n = 0 := by
  classical
  have h1 := congrArg (expSum (none : Option (J × Fin 3))) h
  have h3 : expSum (none : Option (J × Fin 3)) (rotB J ^ n) = Multiplicative.ofAdd n := expSum_zpow _ _
  rw [h3, _root_.map_one] at h1
  exact Multiplicative.ofAdd.injective h1

/-- The rotations of the rows and their inverses, together with the empty word. The letter `b` does not occur here. -/
def rowLetters (J : Type*) : Set (Rot J) := {g | g = 1 ∨ ∃ (j : J) (i : Fin 3), g = rot j i ∨ g = (rot j i)⁻¹}

/-- The products of at most `N` factors from the rotations of the rows and their inverses. -/
def rowWords (J : Type*) (N : ℕ) : Set (Rot J) := rowLetters J ^ N

theorem rowWords_subset (N : ℕ) : rowWords J N ⊆ words J N := by
  refine Set.pow_subset_pow_left ?_
  rintro g (rfl | ⟨j, i, h⟩)
  · exact one_mem_letters
  · exact Or.inr ⟨some (j, i), h⟩

theorem rowWords_mono {N N' : ℕ} (h : N ≤ N') : rowWords J N ⊆ rowWords J N' :=
  Set.pow_subset_pow_right (Or.inl rfl) h

theorem mul_mem_rowWords {N N' : ℕ} {g g' : Rot J} (h : g ∈ rowWords J N) (h' : g' ∈ rowWords J N') :
    g * g' ∈ rowWords J (N + N') := by
  rw [rowWords, pow_add]
  exact Set.mul_mem_mul h h'

theorem quot_mem_rowWords (j : J) (k i : Fin 3) : (rot j k)⁻¹ * rot j i ∈ rowWords J 2 := by
  have h1 : (rot j k)⁻¹ ∈ rowWords J 1 := by
    rw [rowWords, pow_one]
    exact Or.inr ⟨j, k, Or.inr rfl⟩
  have h2 : rot j i ∈ rowWords J 1 := by
    rw [rowWords, pow_one]
    exact Or.inr ⟨j, i, Or.inl rfl⟩
  exact mul_mem_rowWords h1 h2

theorem quot_inv_mem_rowWords (j : J) (k i : Fin 3) : ((rot j k)⁻¹ * rot j i)⁻¹ ∈ rowWords J 2 := by
  rw [mul_inv_rev, inv_inv]
  exact quot_mem_rowWords j i k

/-- A product of rotations of the rows is a power of `b` only if it is the identity. -/
theorem eq_one_of_rowWords {N : ℕ} {g : Rot J} (hg : g ∈ rowWords J N) (h : g ∈ Subgroup.zpowers (rotB J)) : g = 1 := by
  classical
  -- its reduced word does not contain the letter `b`
  have h1 : ∀ N, ∀ g ∈ rowWords J N, ∀ t ∈ g.toWord, t.1 ≠ none := by
    intro N
    induction N with
    | zero =>
      intro g hg t ht
      rw [rowWords, pow_zero] at hg
      rw [Set.mem_one.1 hg, toWord_one] at ht
      exact absurd ht List.not_mem_nil
    | succ N ih =>
      intro g hg t ht
      rw [rowWords, pow_succ] at hg
      obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Set.mem_mul.1 hg
      rcases List.mem_append.1 ((toWord_mul_sublist g₁ g₂).subset ht) with h2 | h2
      · exact ih g₁ hg₁ t h2
      · rcases hg₂ with rfl | ⟨j, i, rfl | rfl⟩
        · exact absurd h2 List.not_mem_nil
        · rw [rot, toWord_of, List.mem_singleton] at h2
          rw [h2]
          exact Option.some_ne_none _
        · rw [rot, toWord_inv, toWord_of, invRev, List.map_singleton, List.reverse_singleton, List.mem_singleton] at h2
          rw [h2]
          exact Option.some_ne_none _
  rw [← toWord_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  exact fun t ht => h1 N g hg t ht (fst_eq_of_mem_zpowers isReduced_toWord (by rwa [mk_toWord]) t ht)

end Short

section Lost

variable [MulAction (Rot J) X]

/-- The source `i` of a target in a row of three rotations. -/
def srcOf (q : J × X) (i : Fin 3) : X := (rot q.1 i)⁻¹ • q.2

/-- A target is special for `A` if one of its three sources lies in `A`. -/
def Special (A : Set X) (q : J × X) : Prop := ∃ i, srcOf q i ∈ A

/-- Words with at most `N` letters do not move points of `A` into `A`, except for powers of `b`. -/
def Apart (J : Type*) {X : Type*} [MulAction (Rot J) X] (N : ℕ) (A : Set X) : Prop :=
  ∀ g ∈ words J N, ∀ x ∈ A, g • x ∈ A → g ∈ Subgroup.zpowers (rotB J)

/-- **The assumption of Lemma 7 (b).** The products of at most four rotations of the rows and their inverses move `A` off itself,
except for the identity. -/
def RowApart (J : Type*) {X : Type*} [MulAction (Rot J) X] (A : Set X) : Prop :=
  ∀ g ∈ rowWords J 4, g ≠ 1 → Disjoint (g • A) A

variable {A : Set X}

theorem RowApart.eq_one (hA : RowApart J A) {g : Rot J} (hg : g ∈ rowWords J 4) {x : X} (hx : x ∈ A) (hgx : g • x ∈ A) :
    g = 1 := by
  by_contra h
  exact Set.disjoint_left.1 (hA g hg h) (Set.smul_mem_smul_set hx) hgx

/-- A product of rotations of the rows that is a power of `b` is the identity. So the test in Section 6.1 gives the assumption of
Lemma 7 (b). -/
theorem Apart.rowApart (hA : Apart J 4 A) : RowApart J A := by
  intro g hg h1
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hgx
  exact h1 (eq_one_of_rowWords hg (hA g (rowWords_subset 4 hg) x hx hgx))

theorem srcOf_eq (q : J × X) (i k : Fin 3) : srcOf q k = ((rot q.1 k)⁻¹ * rot q.1 i) • srcOf q i := by
  rw [srcOf, srcOf, mul_smul, smul_inv_smul]

/-- A special target has lost only one source. -/
theorem lost_unique (hA : RowApart J A) {q : J × X} {i k : Fin 3} (hi : srcOf q i ∈ A) (hk : srcOf q k ∈ A) :
    i = k := by
  rw [srcOf_eq q i k] at hk
  have h1 := hA.eq_one (rowWords_mono (by norm_num) (quot_mem_rowWords q.1 k i)) hi hk
  exact (rot_injective (inv_mul_eq_one.1 h1)).2.symm

/-- Different special targets have different sources. -/
theorem special_inj (hA : RowApart J A) {q q' : J × X} {i i' k k' : Fin 3} (hi : srcOf q i ∈ A)
    (hi' : srcOf q' i' ∈ A) (hk : k ≠ i) (hk' : k' ≠ i') (e : srcOf q k = srcOf q' k') : q = q' ∧ k = k' := by
  rw [srcOf_eq q i k, srcOf_eq q' i' k'] at e
  have e1 : srcOf q' i' = (((rot q'.1 k')⁻¹ * rot q'.1 i')⁻¹ * ((rot q.1 k)⁻¹ * rot q.1 i)) • srcOf q i := by
    rw [mul_smul, e, inv_smul_smul]
  have h1 := hA.eq_one (mul_mem_rowWords (quot_inv_mem_rowWords q'.1 k' i') (quot_mem_rowWords q.1 k i)) hi
    (by rw [← e1]; exact hi')
  -- two reduced words of length two are equal
  have h2' := inv_mul_of_inj (fun h => hk' (Prod.ext_iff.1 (Option.some.inj h)).2)
    (fun h => hk (Prod.ext_iff.1 (Option.some.inj h)).2) (inv_mul_eq_one.1 h1)
  have h3' := Prod.ext_iff.1 (Option.some.inj h2'.1)
  have h2 : q.1 = q'.1 := h3'.1.symm
  have h3 : k = k' := h3'.2.symm
  have h4 : i = i' := (Prod.ext_iff.1 (Option.some.inj h2'.2)).2.symm
  have e2 : srcOf q' i' = srcOf q i := by
    rw [e1, ← h2, ← h3, ← h4, inv_mul_cancel, one_smul]
  refine ⟨Prod.ext h2 ?_, h3⟩
  rw [srcOf, srcOf, ← h2, ← h4] at e2
  exact (smul_left_cancel _ e2).symm

theorem two_le_card_labels {P : Fin 3 → Prop} [DecidablePred P] (h : ∀ i k, ¬ P i → ¬ P k → i = k) :
    2 ≤ (Finset.univ.filter P).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) P
  have h2 : (Finset.univ.filter fun i => ¬ P i).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi k hk => h i k ?_ ?_
    · exact (Finset.mem_filter.1 hi).2
    · exact (Finset.mem_filter.1 hk).2
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

open Classical in
/-- The edges between the targets in `F` and the sources in `Y`. -/
noncomputable def edgesTo (F : Finset (J × X)) (Y : Finset X) : Finset ((J × X) × Fin 3) :=
  (F ×ˢ Finset.univ).filter fun p => srcOf p.1 p.2 ∈ Y

open Classical in
theorem card_edgesTo (F : Finset (J × X)) (Y : Finset X) :
    (edgesTo F Y).card = ∑ q ∈ F, (Finset.univ.filter fun i => srcOf q i ∈ Y).card := by
  rw [edgesTo, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.card_filter]

theorem mul_card_le_edgesTo {F : Finset (J × X)} {Y : Finset X} {a : ℕ}
    (h : ∀ q ∈ F, ∀ s : Finset (Fin 3), (∀ i, srcOf q i ∈ Y → i ∈ s) → a ≤ s.card) :
    a * F.card ≤ (edgesTo F Y).card := by
  classical
  rw [card_edgesTo, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun q hq => h q hq _ fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩

theorem two_mul_card_le_edgesTo {F : Finset (J × X)} {Y : Finset X}
    (h : ∀ q ∈ F, ∀ i k, srcOf q i ∉ Y → srcOf q k ∉ Y → i = k) : 2 * F.card ≤ (edgesTo F Y).card := by
  classical
  refine mul_card_le_edgesTo fun q hq s hs => ?_
  refine (two_le_card_labels (P := fun i => srcOf q i ∈ Y) (h q hq)).trans (Finset.card_le_card fun i hi => ?_)
  exact hs i (Finset.mem_filter.1 hi).2

theorem three_mul_card_le_edgesTo {F : Finset (J × X)} {Y : Finset X} (h : ∀ q ∈ F, ∀ i, srcOf q i ∈ Y) :
    3 * F.card ≤ (edgesTo F Y).card := by
  refine mul_card_le_edgesTo fun q hq s hs => ?_
  have h1 : s = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => hs i (h q hq i)
  rw [h1, Finset.card_univ, Fintype.card_fin]

open Classical in
theorem edgesTo_filter (F : Finset (J × X)) (Y : Finset X) (P : J × X → Prop) :
    (edgesTo (F.filter P) Y).card + (edgesTo (F.filter fun q => ¬ P q) Y).card = (edgesTo F Y).card := by
  rw [card_edgesTo, card_edgesTo, card_edgesTo]
  exact Finset.sum_filter_add_sum_filter_not F P _

open Classical in
/-- **The sources of special targets.** They are twice as many as the special targets. -/
theorem two_mul_card_special (hA : RowApart J A) {F : Finset (J × X)} {Y : Finset X}
    (hY : ∀ q ∈ F, ∀ i, srcOf q i ∉ A → srcOf q i ∈ Y) :
    2 * (F.filter (Special A)).card ≤
      (Y.filter fun x => ∃ q : J × X, ∃ i k, k ≠ i ∧ srcOf q i ∈ A ∧ x = srcOf q k).card := by
  let D : Finset ((J × X) × Fin 3) := ((F.filter (Special A)) ×ˢ Finset.univ).filter fun p => srcOf p.1 p.2 ∉ A
  have h1 : 2 * (F.filter (Special A)).card ≤ D.card := by
    have hD : D.card = ∑ q ∈ F.filter (Special A), (Finset.univ.filter fun i => srcOf q i ∉ A).card := by
      change (((F.filter (Special A)) ×ˢ Finset.univ).filter fun p : (J × X) × Fin 3 => srcOf p.1 p.2 ∉ A).card = _
      rw [Finset.card_filter (fun p : (J × X) × Fin 3 => srcOf p.1 p.2 ∉ A), Finset.sum_product]
      exact Finset.sum_congr rfl fun q _ => (Finset.card_filter _ _).symm
    rw [hD, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q _ => ?_
    exact two_le_card_labels fun i k hi hk => lost_unique hA (not_not.1 hi) (not_not.1 hk)
  refine h1.trans (Finset.card_le_card_of_injOn (fun p => srcOf p.1 p.2) (fun p hp => ?_) fun p hp p' hp' e => ?_)
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 (Finset.mem_product.1 h2).1
    obtain ⟨i, hi⟩ := h5
    refine Finset.mem_filter.2 ⟨hY _ h4 _ h3, p.1, i, p.2, fun h6 => h3 ?_, hi, rfl⟩
    rw [h6]
    exact hi
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨_, i, hi⟩ := Finset.mem_filter.1 (Finset.mem_product.1 h2).1
    obtain ⟨h2', h3'⟩ := Finset.mem_filter.1 hp'
    obtain ⟨_, i', hi'⟩ := Finset.mem_filter.1 (Finset.mem_product.1 h2').1
    obtain ⟨e1, e2⟩ := special_inj hA hi hi' (fun h6 => h3 (by rw [h6]; exact hi))
      (fun h6 => h3' (by rw [h6]; exact hi')) e
    exact Prod.ext e1 e2

/-- **Sets of sources.** All rotation edges of a source are present. So a finite set of sources has twice as many
neighbors, already in the rows of three rotations. -/
theorem two_mul_card_sources [Finite J] [Nonempty J] {X₀ : Set X} (hX₀ : ∀ (g : Rot J), ∀ x ∈ X₀, g • x ∈ X₀)
    (hcyc : ∀ x ∈ X₀, IsCyclic (stabilizer (Rot J) x)) {E : Finset X} (hE : ∀ x ∈ E, x ∈ X₀) {Y : Finset (J × X)}
    (hY : ∀ x ∈ E, ∀ j i, (j, rot j i • x) ∈ Y) : 2 * E.card ≤ Y.card := by
  classical
  haveI := Fintype.ofFinite J
  let F : Finset (J × X) := (E ×ˢ (Finset.univ : Finset (J × Fin 3))).image fun p => (p.2.1, rot p.2.1 p.2.2 • p.1)
  let D : Finset ((J × X) × Fin 3) :=
    (E ×ˢ (Finset.univ : Finset (J × Fin 3))).image fun p => ((p.2.1, rot p.2.1 p.2.2 • p.1), p.2.2)
  have hF : ∀ q ∈ F, q.2 ∈ X₀ := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact hX₀ _ _ (hE _ (Finset.mem_product.1 hp).1)
  have h1 := card_rows_le hX₀ hcyc hE hF (D := D) fun p hp => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨Finset.mem_image_of_mem _ ha, ?_⟩
    change (rot a.2.1 a.2.2)⁻¹ • rot a.2.1 a.2.2 • a.1 ∈ E
    rw [inv_smul_smul]
    exact (Finset.mem_product.1 ha).1
  have h2 : D.card = E.card * (Fintype.card J * 3) := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rintro ⟨x, j, i⟩ ⟨x', j', i'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, e1⟩, rfl⟩ := e
    rw [smul_left_cancel _ e1]
  have h3 : F.card ≤ Y.card := Finset.card_le_card fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact hY _ (Finset.mem_product.1 hp).1 _ _
  have h4 := card_links (rotB J) E
  have h5 : 1 ≤ Fintype.card J := Fintype.card_pos
  have h6 : E.card * 3 ≤ E.card * (Fintype.card J * 3) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Rows of three rotations with holes (used for the center).** The set `T` is invariant, and the reserved part `A` of
`T` is thin in the sense of Lemma 7 (b). If every row takes the sources in `T \ A` to all of `T`, then finite
sets have at least `4/3` times as many neighbors. -/
theorem expands_holes [Finite J] [Nonempty J] {T : Set X} (hT : ∀ (g : Rot J), ∀ x ∈ T, g • x ∈ T)
    (hcyc : ∀ x ∈ T, IsCyclic (stabilizer (Rot J) x)) (hA : RowApart J A) :
    Expands (T \ A) (fun _ : J => T) Prod.fst (fun p : J × Fin 3 => rot p.1 p.2) (1 + 1 / 3) := by
  classical
  constructor
  · intro E Y hE hY
    have h1 := two_mul_card_sources hT hcyc (fun x hx => (hE x hx).1) (Y := Y) fun x hx j i =>
      hY x hx (j, i) (hT _ _ (hE x hx).1)
    have h2 : (2 * E.card : ℝ) ≤ Y.card := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    linarith
  · intro F Y hF hY
    let Y' := Y.filter fun x => x ∈ T \ A
    have hsrc : ∀ q ∈ F, ∀ i, srcOf q i ∉ A → srcOf q i ∈ Y' := fun q hq i hi => by
      have h1 : srcOf q i ∈ T \ A := ⟨hT _ _ (hF q hq), hi⟩
      exact Finset.mem_filter.2 ⟨hY q hq (q.1, i) rfl h1, h1⟩
    have h1 := card_rows_le hT hcyc (Y := Y') (fun x hx => (Finset.mem_filter.1 hx).2.1) hF (D := edgesTo F Y')
      fun p hp => by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
        exact ⟨(Finset.mem_product.1 h2).1, h3⟩
    have h2 := edgesTo_filter F Y' (Special A)
    have h3 : 2 * (F.filter (Special A)).card ≤ (edgesTo (F.filter (Special A)) Y').card :=
      two_mul_card_le_edgesTo fun q hq i k hi hk => by
        have h4 := (Finset.mem_filter.1 hq).1
        exact lost_unique hA (by_contra fun h => hi (hsrc q h4 i h)) (by_contra fun h => hk (hsrc q h4 k h))
    have h4 : 3 * (F.filter fun q => ¬ Special A q).card ≤ (edgesTo (F.filter fun q => ¬ Special A q) Y').card :=
      three_mul_card_le_edgesTo fun q hq i => by
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hq
        exact hsrc q h5 i fun h => h6 ⟨i, h⟩
    have h5 := (two_mul_card_special hA hsrc).trans (Finset.card_filter_le _ _)
    have h6 := Finset.card_filter_add_card_filter_not (s := F) (Special A)
    have h7 := card_links (rotB J) Y'
    have h8 : Y'.card ≤ Y.card := Finset.card_filter_le _ _
    have h9 : 4 * F.card ≤ 3 * Y.card := by omega
    have h10 : (4 * F.card : ℝ) ≤ 3 * Y.card := by exact_mod_cast h9
    linarith

/-! ### Lemma 7 in the form of the text -/

/-- **Lemma 7 (a).** Let `F` be a finite set of pairs `(j, y)` and `Y` a finite set of points. There are at most as many triples
`(j, y, i)` with `(j, y) ∈ F` and `a_{j,i}⁻¹ y ∈ Y` as there are pairs in `F` and ends in `Y` together. All points belong to
an invariant set `X₀` on which the stabilizers are cyclic. In the text this is the set of all nonzero vectors. -/
theorem lemma7_a {X₀ : Set X} (hX₀ : ∀ (g : Rot J), ∀ x ∈ X₀, g • x ∈ X₀)
    (hcyc : ∀ x ∈ X₀, IsCyclic (stabilizer (Rot J) x)) {F : Finset (J × X)} (hF : ∀ q ∈ F, q.2 ∈ X₀) {Y : Finset X}
    (hY : ∀ x ∈ Y, x ∈ X₀) : (edgesTo F Y).card ≤ F.card + (runEnds (rotB J) Y).card :=
  card_rows_le hX₀ hcyc hY hF fun p hp => by
    classical
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨(Finset.mem_product.1 h1).1, h2⟩

open Classical in
/-- **Lemma 7 (b).** Suppose that `g A` and `A` are disjoint for every product `g ≠ 1` of at most four factors `a_{j,i}` and
`a_{j,i}⁻¹`. Then for every pair `(j, y)` there is at most one `i` with `a_{j,i}⁻¹ y` in `A`. If a finite set `F` contains `p` pairs
for which there is such an `i`, then the points `a_{j,k}⁻¹ y` with `k ≠ i` of these pairs are `2 p` different points. -/
theorem lemma7_b (hA : ∀ g ∈ rowWords J 4, g ≠ 1 → Disjoint (g • A) A) :
    (∀ (q : J × X) (i k : Fin 3), srcOf q i ∈ A → srcOf q k ∈ A → i = k) ∧
      ∀ F : Finset (J × X), ((((F.filter (Special A)) ×ˢ Finset.univ).filter fun p : (J × X) × Fin 3 =>
        srcOf p.1 p.2 ∉ A).image fun p => srcOf p.1 p.2).card = 2 * (F.filter (Special A)).card := by
  have hA' : RowApart J A := hA
  refine ⟨fun q i k hi hk => lost_unique hA' hi hk, fun F => ?_⟩
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_filter, Finset.sum_product, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Finset.card_filter]
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hq).2
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) fun k => srcOf q k ∈ A
    have h2 : (Finset.univ.filter fun k => srcOf q k ∈ A) = {i} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hk => lost_unique hA' hk.2 hi, fun hk => ⟨Finset.mem_univ _, hk ▸ hi⟩⟩
    rw [h2, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    change (Finset.univ.filter fun k => srcOf q k ∉ A).card = 2
    omega
  · intro p hp p' hp' e
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨_, i, hi⟩ := Finset.mem_filter.1 (Finset.mem_product.1 h2).1
    obtain ⟨h2', h3'⟩ := Finset.mem_filter.1 hp'
    obtain ⟨_, i', hi'⟩ := Finset.mem_filter.1 (Finset.mem_product.1 h2').1
    obtain ⟨e1, e2⟩ := special_inj hA' hi hi' (fun h6 => h3 (by rw [h6]; exact hi))
      (fun h6 => h3' (by rw [h6]; exact hi')) e
    exact Prod.ext e1 e2

end Lost

end Paper4
