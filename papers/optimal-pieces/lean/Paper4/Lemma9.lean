import Paper4.ShortChoices
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Paper 4: Lemma 9 with its printed conditions (Section 7.2)

`Criterion` lists the conditions of Lemma 9 as they are printed. The letters are all labels except the identity labels, and
`FreeGroup.norm` is the length of a reduced word. `Criterion.shortChoices` derives from them the conditions that the proof uses.
In the other direction `ShortChoices.criterion` shows that the printed conditions hold in the two constructions.
-/

namespace Paper4

open scoped Classical

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ} {idl : J → ι}

section Words

/-- The letters are all labels except the identity labels. -/
abbrev Letter (row : ι → J) (idl : J → ι) : Type _ := {i : ι // i ≠ idl (row i)}

/-- The motion of a word in the letters. -/
def wordMotion (row : ι → J) (idl : J → ι) (s : ι → Γ) : FreeGroup (Letter row idl) →* Γ := FreeGroup.lift fun i => s i.1

theorem lift_map_val (w : FreeGroup (Letter row idl)) :
    FreeGroup.lift s (FreeGroup.map Subtype.val w) = wordMotion row idl s w := by
  have h : (FreeGroup.lift s).comp (FreeGroup.map Subtype.val) = wordMotion row idl s := by
    ext i
    simp [wordMotion]
  exact DFunLike.congr_fun h w

/-- A product of at most `k` labels and inverse labels is a word of length at most `k` in the letters. -/
theorem exists_word (k : ℕ) : ∀ g ∈ wordBall row idl k, ∃ w : FreeGroup (Letter row idl),
    w.norm ≤ k ∧ FreeGroup.map Subtype.val w = g := by
  have hlab : ∀ i, ∃ w : FreeGroup (Letter row idl), w.norm ≤ 1 ∧ FreeGroup.map Subtype.val w = lab row idl i := by
    intro i
    by_cases h : i = idl (row i)
    · exact ⟨1, by rw [FreeGroup.norm_one]; exact Nat.zero_le 1, by rw [_root_.map_one, lab, if_pos h]⟩
    · exact ⟨FreeGroup.of ⟨i, h⟩, (FreeGroup.norm_of _).le, by rw [lab, if_neg h]; simp⟩
  induction k with
  | zero =>
    rintro g (rfl : g = 1)
    exact ⟨1, FreeGroup.norm_one.le, _root_.map_one _⟩
  | succ k ih =>
    rintro g (hg | ⟨h, hh, i, rfl | rfl⟩)
    · obtain ⟨w, h1, h2⟩ := ih g hg
      exact ⟨w, h1.trans (Nat.le_succ k), h2⟩
    · obtain ⟨w, h1, h2⟩ := ih h hh
      obtain ⟨w', h3, h4⟩ := hlab i
      exact ⟨w' * w, (FreeGroup.norm_mul_le _ _).trans (by omega), by rw [_root_.map_mul, h2, h4]⟩
    · obtain ⟨w, h1, h2⟩ := ih h hh
      obtain ⟨w', h3, h4⟩ := hlab i
      exact ⟨w'⁻¹ * w, (FreeGroup.norm_mul_le _ _).trans (by rw [FreeGroup.norm_inv_eq]; omega), by
        rw [_root_.map_mul, _root_.map_inv, h2, h4]⟩

/-- A word of length at most `k` in the letters is a product of at most `k` labels and inverse labels. -/
theorem map_mem_wordBall {k : ℕ} {w : FreeGroup (Letter row idl)} (hw : w.norm ≤ k) :
    FreeGroup.map Subtype.val w ∈ wordBall row idl k := by
  have key : ∀ L : List (Letter row idl × Bool), FreeGroup.map Subtype.val (FreeGroup.mk L) ∈ wordBall row idl L.length := by
    intro L
    induction L with
    | nil => exact _root_.map_one (FreeGroup.map (Subtype.val : Letter row idl → ι))
    | cons l L ih =>
      obtain ⟨i, b⟩ := l
      have h1 : FreeGroup.mk ((i, b) :: L) = FreeGroup.mk [(i, b)] * FreeGroup.mk L := by
        rw [FreeGroup.mul_mk]
        rfl
      have h2 : lab row idl i.1 = FreeGroup.of i.1 := if_neg i.2
      refine Or.inr ⟨_, ih, i.1, ?_⟩
      rw [h1, _root_.map_mul, h2]
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
  have h1 := key w.toWord
  rw [FreeGroup.mk_toWord] at h1
  exact wordBall_mono hw h1

end Words

variable [Fintype ι]

/-- A source is reserved if a walk in `J`, possibly without edges, leads to it from a mark. -/
def Reserved (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (x : Z) : Prop :=
  ∃ (l : ℕ) (y : ℕ → Z) (a b : ℕ → ι) (q : J × Z), IsWalk S T row s l y a b ∧ IsMark S T row s q ∧ y 0 = q.2 ∧ y l = x

/-- The marked points `g x`, where `g` runs through the words of length at most `k` in the letters. -/
def markedNear (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (idl : J → ι) (k : ℕ) (x : Z) : Set Z :=
  {y | (∃ j, IsMark S T row s (j, y)) ∧ ∃ w : FreeGroup (Letter row idl), w.norm ≤ k ∧ wordMotion row idl s w • x = y}

/-- The edges from `x` to `s x` between points of `Y`, for all labels `s` except the identity labels. -/
noncomputable def letterEdges (row : ι → J) (s : ι → Γ) (idl : J → ι) (Y : Finset Z) : Finset (Z × ι) :=
  (Y ×ˢ (Finset.univ : Finset ι)).filter fun e => e.2 ≠ idl (row e.2) ∧ s e.2 • e.1 ∈ Y

/-- **The conditions of Lemma 9.** The sources are the points of `S`, the targets of row `j` are the points of `T j`, and `idl j` is the
identity label of row `j`. The fields `one` to `five` are the numbered conditions. -/
structure Criterion (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (idl : J → ι) (W N : ℕ) : Prop where
  rows : Nontrivial J
  row_idl : ∀ j, row (idl j) = j
  s_idl : ∀ j, s (idl j) = 1
  sub : ∀ j, S ⊆ T j
  degree : ∀ q : J × Z, q.2 ∈ T q.1 → 1 ≤ deg S row s q ∧ deg S row s q ≤ 3
  own : ∀ q, IsMark S T row s q → srcs S row s q = {q.2}
  pos : 1 ≤ W
  large : 24 * (Fintype.card ι ^ 2 + 1) ^ W ≤ N
  one : ∀ l x a b, IsWalk S T row s l x a b → l < W
  two : ∀ l x a b q q', IsWalk S T row s l x a b → IsMark S T row s q → IsMark S T row s q' → x 0 = q.2 → x l = q'.2 → q = q'
  three : ∀ q, IsMark S T row s q → Set.InjOn (fun w => wordMotion row idl s w • q.2) {w | w.norm ≤ 4 * N}
  three' : ∀ q, IsMark S T row s q → (markedNear S T row s idl (4 * N) q.2).encard ≤ 3
  four : (∃ q, IsMark S T row s q ∧ (markedNear S T row s idl (4 * N) q.2).encard = 3) →
    ∀ q : J × Z, q.2 ∈ T q.1 → deg S row s q = 3 → ∃ x ∈ srcs S row s q, ¬Reserved S T row s x
  five : ∀ Y : Finset Z, (∀ y ∈ Y, y ∈ S ∨ ∃ j, y ∈ T j) →
    ((letterEdges row s idl Y).card : ℝ) ≤ (1 + 1 / (4 * N + 1)) * Y.card

variable {W N : ℕ}

/-- The printed conditions give the conditions that the proof uses. -/
theorem Criterion.shortChoices (h : Criterion S T row s idl W N) : ∃ κ, ShortChoices S T row s idl W N κ := by
  have hsrc : ∀ q, IsMark S T row s q → ∀ x, x ∈ srcs S row s q ↔ x = q.2 := fun q hq x => by
    rw [h.own q hq, Finset.mem_singleton]
  -- a walk without edges shows that no source carries two marks
  have hone : ∀ q q', IsMark S T row s q → IsMark S T row s q' → q.2 = q'.2 → q = q' := fun q q' hq hq' e =>
    h.two 0 (fun _ => q.2) (fun _ => idl q.1) (fun _ => idl q.1) q q'
      ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (by omega)⟩ hq hq' rfl e
  have hwords : ∀ q, IsMark S T row s q → ∀ g ∈ wordBall row idl (4 * N), ∀ g' ∈ wordBall row idl (4 * N),
      FreeGroup.lift s g • q.2 = FreeGroup.lift s g' • q.2 → g = g' := by
    intro q hq g hg g' hg' e
    obtain ⟨w, hw, rfl⟩ := exists_word _ g hg
    obtain ⟨w', hw', rfl⟩ := exists_word _ g' hg'
    rw [lift_map_val, lift_map_val] at e
    rw [h.three q hq hw hw' e]
  have hfew : ∀ κ : ℕ, (∀ q, IsMark S T row s q → (markedNear S T row s idl (4 * N) q.2).encard ≤ κ) →
      ∀ q, IsMark S T row s q → ∀ Q : Finset (J × Z), (∀ q' ∈ Q, IsMark S T row s q' ∧
        ∃ g ∈ wordBall row idl (4 * N), FreeGroup.lift s g • q.2 = q'.2) → Q.card ≤ κ := by
    intro κ hκ q hq Q hQ
    have h1 : (Q.image Prod.snd).card = Q.card :=
      Finset.card_image_of_injOn fun a ha b hb e => hone a b (hQ a ha).1 (hQ b hb).1 e
    have h2 : ((Q.image Prod.snd : Finset Z) : Set Z) ⊆ markedNear S T row s idl (4 * N) q.2 := by
      intro y hy
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨h3, g, hg, h4⟩ := hQ q' hq'
      obtain ⟨w, hw, rfl⟩ := exists_word _ g hg
      exact ⟨⟨q'.1, h3⟩, w, hw, by rw [← lift_map_val, h4]⟩
    have h3 := (Set.encard_le_encard h2).trans (hκ q hq)
    rw [Set.encard_coe_eq_coe_finsetCard, h1] at h3
    exact_mod_cast h3
  have hedges : ∀ (Y : Finset Z) (K : Finset (Z × ι)), (∀ e ∈ K, e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y ∧ e.2 ≠ idl (row e.2) ∧ e.1 ∈ S ∧
      s e.2 • e.1 ∈ T (row e.2)) → (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card := by
    intro Y K hK
    have h1 : K ⊆ letterEdges row s idl (Y.filter fun y => y ∈ S ∨ ∃ j, y ∈ T j) := fun e he => by
      obtain ⟨h2, h3, h4, h5, h6⟩ := hK e he
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨h2, Or.inl h5⟩, Finset.mem_univ _⟩, h4,
        Finset.mem_filter.2 ⟨h3, Or.inr ⟨_, h6⟩⟩⟩
    have h2 := h.five (Y.filter fun y => y ∈ S ∨ ∃ j, y ∈ T j) fun y hy => (Finset.mem_filter.1 hy).2
    have h3 : (K.card : ℝ) ≤ (1 + 1 / (4 * N + 1)) * Y.card := by
      have h4 : (K.card : ℝ) ≤ (letterEdges row s idl (Y.filter fun y => y ∈ S ∨ ∃ j, y ∈ T j)).card := by
        exact_mod_cast Finset.card_le_card h1
      have h5 : ((Y.filter fun y => y ∈ S ∨ ∃ j, y ∈ T j).card : ℝ) ≤ Y.card := by
        exact_mod_cast Finset.card_filter_le _ _
      exact h4.trans (h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
    have h6 : (4 * N + 1 : ℝ) * K.card ≤ (4 * N + 1 + 1) * Y.card := by
      have h7 : (0 : ℝ) < 4 * N + 1 := by positivity
      have h8 := mul_le_mul_of_nonneg_left h3 h7.le
      have h9 : (4 * N + 1 : ℝ) * ((1 + 1 / (4 * N + 1)) * Y.card) = (4 * N + 1 + 1) * Y.card := by
        field_simp
      linarith
    exact_mod_cast h6
  have key : ∀ κ : ℕ, (∀ q, IsMark S T row s q → (markedNear S T row s idl (4 * N) q.2).encard ≤ κ) →
      (κ ≤ 2 ∨ κ ≤ 3 ∧ ∀ q : J × Z, q.2 ∈ T q.1 → deg S row s q = 3 → ∃ x ∈ srcs S row s q,
        ∀ l y a b q', IsWalk S T row s l y a b → IsMark S T row s q' → y 0 ∈ srcs S row s q' → y l ≠ x) →
      ShortChoices S T row s idl W N κ := fun κ h1 h2 =>
    { row_idl := h.row_idl
      s_idl := h.s_idl
      rows := h.rows
      sub := h.sub
      one_le := fun q hq => (h.degree q hq).1
      le_three := fun q hq => (h.degree q hq).2
      walk := fun x a b hw => lt_irrefl W (h.one W x a b hw)
      marks := fun l x a b q q' hw hq hq' h0 hl => h.two l x a b q q' hw hq hq' ((hsrc q hq _).1 h0) ((hsrc q' hq' _).1 hl)
      words := hwords
      few := hfew κ h1
      edges := hedges
      reserved := h2 }
  by_cases h3 : ∃ q, IsMark S T row s q ∧ (markedNear S T row s idl (4 * N) q.2).encard = 3
  · refine ⟨3, key 3 h.three' (Or.inr ⟨le_rfl, fun q hq hd => ?_⟩)⟩
    obtain ⟨x, hx, hx'⟩ := h.four h3 q hq hd
    exact ⟨x, hx, fun l y a b q' hw hq' hy hyl => hx' ⟨l, y, a, b, q', hw, hq', (hsrc q' hq' _).1 hy, hyl⟩⟩
  · refine ⟨2, key 2 (fun q hq => ?_) (Or.inl le_rfl)⟩
    have h4 := lt_of_le_of_ne (h.three' q hq) fun e => h3 ⟨q, hq, e⟩
    generalize (markedNear S T row s idl (4 * N) q.2).encard = c at h4 ⊢
    lift c to ℕ using ne_top_of_lt h4
    have h5 : c < 3 := by exact_mod_cast h4
    exact_mod_cast (by omega : c ≤ 2)

/-- Conversely, let the conditions that the proof uses hold with at most three marks, let every target with one label be its own source, and
let the edges between all sources and coordinates of targets satisfy the bound. Then the printed conditions hold. In this way they are
checked for the two constructions. -/
theorem ShortChoices.criterion {κ : ℕ} (h : ShortChoices S T row s idl W N κ) (hκ : κ ≤ 3) (hW : 1 ≤ W)
    (hN : 24 * (Fintype.card ι ^ 2 + 1) ^ W ≤ N) (hown : ∀ q, IsMark S T row s q → ∀ x ∈ srcs S row s q, x = q.2)
    (hE : ∀ (Y : Finset Z) (K : Finset (Z × ι)), (∀ y ∈ Y, y ∈ S ∨ ∃ j, y ∈ T j) →
      (∀ e ∈ K, e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y ∧ e.2 ≠ idl (row e.2)) → (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card) :
    Criterion S T row s idl W N := by
  haveI := h.rows
  have hown' : ∀ q, IsMark S T row s q → srcs S row s q = {q.2} := fun q hq => by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (hq.2 ▸ one_pos : 0 < deg S row s q)
    obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.1 hi
    have h1 : (s i)⁻¹ • q.2 ∈ srcs S row s q := mem_srcs.2 ⟨i, hi1, hi2, rfl⟩
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hown q hq _ h1 ▸ h1, hown q hq⟩
  have hself : ∀ q, IsMark S T row s q → q.2 ∈ srcs S row s q := fun q hq => by
    rw [hown' q hq]
    exact Finset.mem_singleton_self _
  have hnear : ∀ q, IsMark S T row s q → (markedNear S T row s idl (4 * N) q.2).encard ≤ κ := by
    intro q hq
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htc' : t.encard = ((κ + 1 : ℕ) : ℕ∞) := by rw [htc]; push_cast; rfl
    have hfin := Set.finite_of_encard_eq_coe htc'
    choose! j w hw using fun y (hy : y ∈ t) => (show ∃ j, ∃ w : FreeGroup (Letter row idl), IsMark S T row s (j, y) ∧ w.norm ≤ 4 * N ∧
      wordMotion row idl s w • q.2 = y from by
        obtain ⟨⟨j, h1⟩, w, h2, h3⟩ := ht hy
        exact ⟨j, w, h1, h2, h3⟩)
    have h1 := h.few q hq (hfin.toFinset.image fun y => (j y, y)) (by
      intro q' hq'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq'
      obtain ⟨h2, h3, h4⟩ := hw y (hfin.mem_toFinset.1 hy)
      exact ⟨h2, _, map_mem_wordBall h3, by rw [lift_map_val]; exact h4⟩)
    rw [Finset.card_image_of_injective _ fun a b e => (Prod.mk.inj e).2] at h1
    rw [hfin.encard_eq_coe_toFinset_card] at htc'
    have h2 : hfin.toFinset.card = κ + 1 := by exact_mod_cast htc'
    omega
  refine ⟨h.rows, h.row_idl, h.s_idl, h.sub, fun q hq => ⟨h.one_le q hq, h.le_three q hq⟩, hown', hW, hN, fun l x a b hw => ?_,
    fun l x a b q q' hw hq hq' hx hx' => ?_, fun q hq w hw w' hw' e => ?_, fun q hq => ?_, fun ⟨q₀, hq₀, h3⟩ q hq hdeg => ?_, fun Y hY => ?_⟩
  · by_contra hl
    rw [not_lt] at hl
    exact h.walk x a b ⟨fun k hk => hw.1 k (hk.trans_le hl), fun k hk => hw.2 k (hk.trans_le hl)⟩
  · exact h.marks l x a b q q' hw hq hq' (hx ▸ hself q hq) (hx' ▸ hself q' hq')
  · refine FreeGroup.map_injective Subtype.val_injective (h.words q hq _ (map_mem_wordBall hw) _ (map_mem_wordBall hw') ?_)
    rw [lift_map_val, lift_map_val]
    exact e
  · exact (hnear q hq).trans (by exact_mod_cast hκ)
  · have h1 := hnear q₀ hq₀
    rw [h3] at h1
    have h2 : 3 ≤ κ := by exact_mod_cast h1
    rcases h.reserved with h4 | ⟨-, h4⟩
    · omega
    · obtain ⟨x, hx, hx'⟩ := h4 q hq hdeg
      refine ⟨x, hx, ?_⟩
      rintro ⟨l, y, a, b, q', hw, hq', h5, h6⟩
      exact hx' l y a b q' hw hq' (h5 ▸ hself q' hq') h6
  · have h1 := hE Y (letterEdges row s idl Y) hY fun e he => by
      obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 he
      exact ⟨(Finset.mem_product.1 h2).1, h4, h3⟩
    have h2 : ((4 : ℝ) * N + 1) * (letterEdges row s idl Y).card ≤ (4 * N + 1 + 1) * Y.card := by exact_mod_cast h1
    have h3 : (0 : ℝ) < 4 * N + 1 := by positivity
    have h4 : (1 + 1 / ((4 : ℝ) * N + 1)) * Y.card = (4 * N + 1 + 1) * Y.card / (4 * N + 1) := by
      field_simp
    rw [h4, le_div_iff₀ h3]
    linarith

/-- **Lemma 9 (a criterion for matchings).** -/
theorem lemma9 (h : Criterion S T row s idl W N) : ∃ P : ι → Set Z, IsRowMatching S T row s P := by
  obtain ⟨κ, h1⟩ := h.shortChoices
  exact h1.exists_matching h.large

/-- **Lemma 9 with clopen pieces.** The sources and the targets of each row form clopen subsets of a countable regular Hausdorff space,
and the motions are homeomorphisms of this space. -/
theorem lemma9_clopen [TopologicalSpace Z] [ContinuousConstSMul Γ Z] [T2Space Z] [RegularSpace Z] [Countable Z]
    (h : Criterion S T row s idl W N) (hS : IsClopen S) (hT : ∀ j, IsClopen (T j)) :
    ∃ P : ι → Set Z, IsRowMatching S T row s P ∧ ∀ i, IsClopen (P i) := by
  haveI : Finite J := Finite.of_injective idl fun j j' e => by rw [← h.row_idl j, e, h.row_idl]
  obtain ⟨κ, h1⟩ := h.shortChoices
  exact h1.exists_clopen_matching h.large hS hT

end Paper4
