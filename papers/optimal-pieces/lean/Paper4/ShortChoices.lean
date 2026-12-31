import Paper4.Layers
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Paper 4: the surplus of a connected set (Section 7.3)

`ShortChoices` collects the conditions of Lemma 9 in the form in which the proof uses them. Words are products of labels, and an
identity label stands for the empty word. The proof of (39) follows the text: large sets, small sets without a target of degree one,
and small sets with such a target. The file `Lemma9` has the lemma with the conditions as they are printed.
-/

namespace Paper4

open scoped Classical

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ} {idl : J → ι}
  {E : Finset (J × Z)}

section Words

/-- Products of at most `k` letters and inverse letters. -/
def wordBall (row : ι → J) (idl : J → ι) : ℕ → Set (FreeGroup ι)
  | 0 => {1}
  | k + 1 => wordBall row idl k ∪
      {g | ∃ h ∈ wordBall row idl k, ∃ i, g = lab row idl i * h ∨ g = (lab row idl i)⁻¹ * h}

theorem wordBall_mono {k l : ℕ} (h : k ≤ l) : wordBall row idl k ⊆ wordBall row idl l := by
  induction l, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ l _ ih => exact ih.trans Set.subset_union_left

theorem lab_mul_mem {k : ℕ} {g : FreeGroup ι} (hg : g ∈ wordBall row idl k) (i : ι) :
    lab row idl i * g ∈ wordBall row idl (k + 1) := Or.inr ⟨g, hg, i, Or.inl rfl⟩

theorem lab_inv_mul_mem {k : ℕ} {g : FreeGroup ι} (hg : g ∈ wordBall row idl k) (i : ι) :
    (lab row idl i)⁻¹ * g ∈ wordBall row idl (k + 1) := Or.inr ⟨g, hg, i, Or.inr rfl⟩

theorem inv_mul_mem_wordBall (k : ℕ) : ∀ (l : ℕ) (g h : FreeGroup ι), g ∈ wordBall row idl k → h ∈ wordBall row idl l →
    g⁻¹ * h ∈ wordBall row idl (k + l) := by
  induction k with
  | zero =>
    intro l g h hg hh
    rw [show g = 1 from hg, inv_one, one_mul, Nat.zero_add]
    exact hh
  | succ k ih =>
    intro l g h hg hh
    have e : k + 1 + l = k + (l + 1) := by omega
    rcases hg with hg | ⟨g', hg', i, rfl | rfl⟩
    · exact wordBall_mono (by omega) (ih l g h hg hh)
    · rw [mul_inv_rev, mul_assoc, e]
      exact ih _ _ _ hg' (lab_inv_mul_mem hh i)
    · rw [mul_inv_rev, inv_inv, mul_assoc, e]
      exact ih _ _ _ hg' (lab_mul_mem hh i)

variable [Fintype ι]

/-- The coordinates of the targets in the first `k` layers around `q₀` are images of the coordinate of `q₀` under short words. -/
theorem coord_word (hs : ∀ j, s (idl j) = 1) {q₀ : J × Z} (k : ℕ) : ∀ q ∈ layer S row s E {q₀} k,
    ∃ g ∈ wordBall row idl (2 * k), FreeGroup.lift s g • q₀.2 = q.2 := by
  induction k with
  | zero =>
    intro q hq
    exact ⟨1, rfl, by rw [_root_.map_one, one_smul, Finset.mem_singleton.1 hq]⟩
  | succ k ih =>
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨g, hg, h⟩ := ih q hq
      exact ⟨g, wordBall_mono (by omega) hg, h⟩
    · obtain ⟨-, q', hq', x, hx, hx'⟩ := Finset.mem_filter.1 hq
      obtain ⟨g, hg, h⟩ := ih q' hq'
      obtain ⟨i, -, -, hix⟩ := mem_srcs.1 hx
      obtain ⟨i', -, -, hix'⟩ := mem_srcs.1 hx'
      refine ⟨lab row idl i * ((lab row idl i')⁻¹ * g), lab_mul_mem (lab_inv_mul_mem hg i') i, ?_⟩
      rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, mul_smul, mul_smul, h, lift_lab hs, lift_lab hs, hix', ← hix, smul_inv_smul]

end Words

variable [Fintype ι]

section Counting

theorem nbhd_subset_source {x : Z} (hx : x ∈ nbhd S row s E) : x ∈ S := by
  obtain ⟨q, -, h⟩ := mem_nbhd.1 hx
  obtain ⟨i, -, h, -⟩ := mem_srcs.1 h
  exact h

theorem degIn_nbhd {q : J × Z} (hq : q ∈ E) : degIn row s (nbhd S row s E) q = deg S row s q := by
  unfold degIn deg
  congr 1
  exact Finset.filter_congr fun i _ => and_congr_right fun hi =>
    ⟨fun h => nbhd_subset_source h, fun h => mem_nbhd.2 ⟨q, hq, mem_srcs.2 ⟨i, hi, h, rfl⟩⟩⟩

theorem sum_deg (h : ∀ q ∈ E, 1 ≤ deg S row s q ∧ deg S row s q ≤ 3) :
    ∑ q ∈ E, deg S row s q + (E.filter fun q => deg S row s q = 1).card =
      2 * E.card + (E.filter fun q => deg S row s q = 3).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨h1, h2⟩ := h q hq
  split_ifs <;> omega

/-- **The edge count (37) for a set of targets.** It combines (36) with condition 5 of Lemma 9. -/
theorem edge_count {M : ℕ} (hs : ∀ j, s (idl j) = 1)
    (hedge : ∀ (Y : Finset Z) (K : Finset (Z × ι)), (∀ e ∈ K, e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y ∧ e.2 ≠ idl (row e.2) ∧ e.1 ∈ S ∧
      s e.2 • e.1 ∈ T (row e.2)) → M * K.card ≤ (M + 1) * Y.card)
    (hT : ∀ q ∈ E, q.2 ∈ T q.1) :
    M * ∑ q ∈ E, deg S row s q ≤ (M + 1) * ((nbhd S row s E).card + E.card) := by
  have h1 : ∑ q ∈ E, deg S row s q = (incs row s (nbhd S row s E) E).card := by
    rw [← sum_degIn]
    exact Finset.sum_congr rfl fun q hq => (degIn_nbhd hq).symm
  have h2 := Finset.card_filter_add_card_filter_not (s := incs row s (nbhd S row s E) E) fun e : Z × ι => e.2 = idl (row e.2)
  have h3 := card_points_le (row := row) (idl := idl) hs (nbhd S row s E) E
  -- the labels other than the identity labels
  have h4 := hedge (nbhd S row s E ∪ E.image Prod.snd)
    ((incs row s (nbhd S row s E) E).filter fun e : Z × ι => ¬e.2 = idl (row e.2)) fun e he => by
      obtain ⟨he, hid⟩ := Finset.mem_filter.1 he
      obtain ⟨hx, hy⟩ := mem_incs.1 he
      exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hy, rfl⟩), hid, nbhd_subset_source hx,
        hT _ hy⟩
  rw [h1, ← h2]
  nlinarith [Nat.mul_le_mul_left (M + 1) h3]

/-- **Marks are rare** in large indecomposable sets, because the balls around them overlap only a few times. -/
theorem marks_sparse {κ R : ℕ} (hs : ∀ j, s (idl j) = 1) (hE : Indecomposable S row s E) (hT : ∀ q ∈ E, q.2 ∈ T q.1)
    (hR : R + 1 ≤ E.card)
    (hfew : ∀ q, IsMark S T row s q → ∀ Q : Finset (J × Z), (∀ q' ∈ Q, IsMark S T row s q' ∧
      ∃ g ∈ wordBall row idl (4 * R), FreeGroup.lift s g • q.2 = q'.2) → Q.card ≤ κ) :
    (R + 1) * (E.filter fun q => deg S row s q = 1).card ≤ κ * E.card := by
  set E₁ := E.filter fun q => deg S row s q = 1 with hE₁
  let r : J × Z → J × Z → Prop := fun q q' => q' ∈ layer S row s E {q} R
  have h1 : ∀ q ∈ E₁, R + 1 ≤ (E.bipartiteAbove r q).card := by
    intro q hq
    have hD : ({q} : Finset (J × Z)) ⊆ E := Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hq).1
    have h2 : (layer S row s E {q} R).card ≤ (E.bipartiteAbove r q).card :=
      Finset.card_le_card fun q' hq' => Finset.mem_filter.2 ⟨layer_subset hD R hq', hq'⟩
    rcases le_card_layer hE hD (Finset.singleton_nonempty q) R with h3 | h3
    · exact h3.trans h2
    · exact hR.trans ((congrArg Finset.card h3).ge.trans h2)
  have h2 : ∀ q' ∈ E, (E₁.bipartiteBelow r q').card ≤ κ := by
    intro q' _
    rcases (E₁.bipartiteBelow r q').eq_empty_or_nonempty with h3 | ⟨q₁, hq₁⟩
    · rw [h3]
      exact Nat.zero_le _
    · have hmark : ∀ q ∈ E₁.bipartiteBelow r q', IsMark S T row s q := fun q hq => by
        obtain ⟨h4, h5⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hq).1
        exact ⟨hT q h4, h5⟩
      refine hfew q₁ (hmark q₁ hq₁) _ fun q hq => ⟨hmark q hq, ?_⟩
      obtain ⟨g₁, hg₁, h4⟩ := coord_word (idl := idl) hs R q' (Finset.mem_filter.1 hq₁).2
      obtain ⟨g, hg, h5⟩ := coord_word (idl := idl) hs R q' (Finset.mem_filter.1 hq).2
      refine ⟨g⁻¹ * g₁, wordBall_mono (by omega) (inv_mul_mem_wordBall _ _ _ _ hg hg₁), ?_⟩
      rw [_root_.map_mul, _root_.map_inv, mul_smul, h4, ← h5, inv_smul_smul]
  calc (R + 1) * E₁.card = ∑ q ∈ E₁, (R + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ E₁, (E.bipartiteAbove r q).card := Finset.sum_le_sum h1
    _ = ∑ q' ∈ E, (E₁.bipartiteBelow r q').card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ q' ∈ E, κ := Finset.sum_le_sum h2
    _ = κ * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Counting

section Criterion

/-- **The conditions of Lemma 9, as the proof uses them.** There are at least two rows, every row has a label with the identity motion,
and every source is a target in every row. Every target has one, two or three labels. Walks of forced choices are shorter than `W` and
do not join different marks. Near a mark short words separate points, and there are at most `κ` marks. If this number is three, then a
target with three labels has a source that is not reserved. Finite graphs of the other motions have hardly more edges than
vertices. -/
structure ShortChoices (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (idl : J → ι) (W N κ : ℕ) : Prop where
  row_idl : ∀ j, row (idl j) = j
  s_idl : ∀ j, s (idl j) = 1
  rows : Nontrivial J
  sub : ∀ j, S ⊆ T j
  one_le : ∀ q : J × Z, q.2 ∈ T q.1 → 1 ≤ deg S row s q
  le_three : ∀ q : J × Z, q.2 ∈ T q.1 → deg S row s q ≤ 3
  walk : ∀ x a b, ¬IsWalk S T row s W x a b
  marks : ∀ l x a b q q', IsWalk S T row s l x a b → IsMark S T row s q → IsMark S T row s q' → x 0 ∈ srcs S row s q →
    x l ∈ srcs S row s q' → q = q'
  words : ∀ q, IsMark S T row s q → ∀ g ∈ wordBall row idl (4 * N), ∀ g' ∈ wordBall row idl (4 * N),
    FreeGroup.lift s g • q.2 = FreeGroup.lift s g' • q.2 → g = g'
  few : ∀ q, IsMark S T row s q → ∀ Q : Finset (J × Z), (∀ q' ∈ Q, IsMark S T row s q' ∧
    ∃ g ∈ wordBall row idl (4 * N), FreeGroup.lift s g • q.2 = q'.2) → Q.card ≤ κ
  edges : ∀ (Y : Finset Z) (K : Finset (Z × ι)), (∀ e ∈ K, e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y ∧ e.2 ≠ idl (row e.2) ∧ e.1 ∈ S ∧
    s e.2 • e.1 ∈ T (row e.2)) → (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card
  reserved : κ ≤ 2 ∨ κ ≤ 3 ∧ ∀ q : J × Z, q.2 ∈ T q.1 → deg S row s q = 3 → ∃ x ∈ srcs S row s q,
    ∀ l y a b q', IsWalk S T row s l y a b → IsMark S T row s q' → y 0 ∈ srcs S row s q' → y l ≠ x

variable {W N κ : ℕ}

/-- **Trees near a mark.** A small connected set of targets with a mark forms a tree with its sources. Its coordinates have the form
`g x` with words `g` of length at most `2 N - 2`, and its sources have this form with words of length at most `2 N`. -/
theorem ShortChoices.forest (h : ShortChoices S T row s idl W N κ) (hN : 1 ≤ N) (hE : Indecomposable S row s E)
    (hc : E.card ≤ N) {q₀ : J × Z} (hq₀ : q₀ ∈ E) (hm : IsMark S T row s q₀) : IsForest S row s E := by
  have hD : ({q₀} : Finset (J × Z)) ⊆ E := Finset.singleton_subset_iff.2 hq₀
  have h1 : layer S row s E {q₀} (N - 1) = E := layer_card_eq hE hD (Finset.singleton_nonempty _) (by omega)
  refine isForest_of_words h.s_idl (x₀ := q₀.2) (W₀ := wordBall row idl (2 * N)) (W := wordBall row idl (2 * N + 1))
    (wordBall_mono (by omega)) (fun i g hg => lab_mul_mem hg i)
    (fun g hg g' hg' => h.words q₀ hm g (wordBall_mono (by omega) hg) g' (wordBall_mono (by omega) hg')) (fun q hq => ?_)
    fun x hx => ?_
  · obtain ⟨g, hg, h2⟩ := coord_word (idl := idl) h.s_idl (N - 1) q (h1.symm ▸ hq)
    exact ⟨g, wordBall_mono (by omega) hg, h2⟩
  · obtain ⟨q, hq, hxq⟩ := mem_nbhd.1 hx
    obtain ⟨g, hg, h2⟩ := coord_word (idl := idl) h.s_idl (N - 1) q (h1.symm ▸ hq)
    obtain ⟨i, -, -, hix⟩ := mem_srcs.1 hxq
    exact ⟨(lab row idl i)⁻¹ * g, wordBall_mono (by omega) (lab_inv_mul_mem hg i), by
      rw [_root_.map_mul, _root_.map_inv, mul_smul, h2, lift_lab h.s_idl, hix]⟩

/-- **The count (38)** for a small set with a mark. -/
theorem ShortChoices.card_of_mark (h : ShortChoices S T row s idl W N κ) (hN : 1 ≤ N) (hT : ∀ q ∈ E, q.2 ∈ T q.1)
    (hE : Indecomposable S row s E) (hc : E.card ≤ N) {q₀ : J × Z} (hq₀ : q₀ ∈ E) (hm : IsMark S T row s q₀) :
    E.card + 1 + (E.filter fun q => deg S row s q = 3).card ≤
      (nbhd S row s E).card + (E.filter fun q => deg S row s q = 1).card := by
  have h1 := h.forest hN hE hc hq₀ hm E subset_rfl ⟨q₀, hq₀⟩ (nbhd S row s E) subset_rfl
  rw [Finset.sum_congr rfl fun q hq => degIn_nbhd hq] at h1
  have h2 := sum_deg fun q hq => ⟨h.one_le q (hT q hq), h.le_three q (hT q hq)⟩
  omega

/-- The count for a set of targets with two labels each. -/
theorem ShortChoices.card_of_two (h : ShortChoices S T row s idl W N κ) (hT : ∀ q ∈ E, q.2 ∈ T q.1) (hne : E.Nonempty)
    (h2 : ∀ q ∈ E, deg S row s q = 2) : E.card + 1 ≤ (nbhd S row s E).card := by
  by_contra hcon
  obtain ⟨x, a, b, hw⟩ := exists_long_walk W E hne (fun q hq => ⟨hT q hq, h2 q hq⟩) (by omega)
  exact h.walk x a b hw

/-- **Three marks around a target of degree three.** Let `q₃` be the only target with three labels in a connected set with three marks.
Remove `q₃`. Every connected component of the rest contains at most one mark. So the three marks lie in three components, and a walk
leads from each of them to the source of `q₃` in its component. Hence all three sources of `q₃` are reserved. -/
theorem ShortChoices.branches (h : ShortChoices S T row s idl W N κ) (hT : ∀ q ∈ E, q.2 ∈ T q.1) (hE : Indecomposable S row s E)
    {q₃ : J × Z} (hq₃ : q₃ ∈ E) (h3 : deg S row s q₃ = 3) (hdeg : ∀ q ∈ E, q ≠ q₃ → deg S row s q ≤ 2)
    (h1 : 3 ≤ (E.filter fun q => deg S row s q = 1).card) : ∀ x ∈ srcs S row s q₃, ∃ l y a b q',
      IsWalk S T row s l y a b ∧ IsMark S T row s q' ∧ y 0 ∈ srcs S row s q' ∧ y l = x := by
  set E' := E.erase q₃ with hE'
  have hT' : ∀ q ∈ E', q.2 ∈ T q.1 := fun q hq => hT q (Finset.mem_of_mem_erase hq)
  have hdeg' : ∀ q ∈ E', deg S row s q = 1 ∨ deg S row s q = 2 := fun q hq => by
    have h4 := h.one_le q (hT' q hq)
    have h5 := hdeg q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    omega
  set M := E.filter fun q => deg S row s q = 1 with hM
  have hME : ∀ q ∈ M, q ∈ E' ∧ deg S row s q = 1 := fun q hq => by
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hq
    exact ⟨Finset.mem_erase.2 ⟨fun e => by rw [e, h3] at h5; omega, h4⟩, h5⟩
  -- the component of a mark contains a source of `q₃`
  have hbranch : ∀ q ∈ M, ∃ x, x ∈ srcs S row s q₃ ∧ ∃ k, ∃ p ∈ layer S row s E' {q} k, x ∈ srcs S row s p := by
    intro q hq
    obtain ⟨hqE, -⟩ := hME q hq
    by_contra hcon
    push Not at hcon
    set F := E.filter fun p => ∃ k, p ∈ layer S row s E' {q} k with hF
    refine hE F (E \ F) (Finset.union_sdiff_of_subset (Finset.filter_subset _ _))
      ⟨q, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hqE, 0, Finset.mem_singleton_self q⟩⟩
      ⟨q₃, Finset.mem_sdiff.2 ⟨hq₃, fun h5 => ?_⟩⟩ Finset.disjoint_sdiff ?_
    · obtain ⟨-, k, hk⟩ := Finset.mem_filter.1 h5
      exact Finset.notMem_erase q₃ E (layer_subset (Finset.singleton_subset_iff.2 hqE) k hk)
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨p, hp, hxp⟩ := mem_nbhd.1 hx
      obtain ⟨p', hp', hxp'⟩ := mem_nbhd.1 hx'
      obtain ⟨-, k, hk⟩ := Finset.mem_filter.1 hp
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hp'
      by_cases e : p' = q₃
      · exact hcon x (e ▸ hxp') k p hk hxp
      · exact h6 (Finset.mem_filter.2 ⟨h5, k + 1, mem_layer_succ (Finset.mem_erase.2 ⟨e, h5⟩) hk ⟨x, hxp', hxp⟩⟩)
  haveI : Nonempty Z := ⟨q₃.2⟩
  choose! f hf hf' using hbranch
  -- a component contains at most one mark
  have hinj : Set.InjOn f (M : Set (J × Z)) := by
    intro q hq q' hq' e
    obtain ⟨k, p, hp, hx⟩ := hf' q hq
    obtain ⟨k', p', hp', hx'⟩ := hf' q' hq'
    obtain ⟨h4, h5⟩ := hME q hq
    obtain ⟨h6, h7⟩ := hME q' hq'
    rw [← e] at hx'
    have h8 : p' ∈ layer S row s E' {q} (k + 1) :=
      mem_layer_succ (layer_subset (Finset.singleton_subset_iff.2 h6) k' hp') hp ⟨f q, hx', hx⟩
    exact eq_of_marks hT' h.marks hdeg' h4 (layer_trans h8 k' q' (layer_symm h6 k' p' hp')) h5 h7
  -- so there is one in the component of every source
  have hsurj : M.image f = srcs S row s q₃ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact hf q hq
    · rw [Finset.card_image_of_injOn hinj]
      have h4 : (srcs S row s q₃).card ≤ deg S row s q₃ := Finset.card_image_le
      omega
  intro x hx
  rw [← hsurj] at hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨k, p, hp, hxp⟩ := hf' q hq
  obtain ⟨h4, h5⟩ := hME q hq
  obtain ⟨l, y, a, b, hw, hy0, hyl⟩ := exists_walk_to_source hT' h.marks hdeg' h4 h5 hp hxp
  exact ⟨l, y, a, b, q, hw, ⟨hT' q h4, h5⟩, hy0, hyl⟩

/-- A finite set of sources has twice as many neighbors, because every source is its own neighbor in at least two rows. -/
theorem ShortChoices.source (h : ShortChoices S T row s idl W N κ) (E : Finset Z) (Y : Finset (J × Z)) (hE : ∀ x ∈ E, x ∈ S)
    (hY : ∀ x ∈ E, ∀ i, s i • x ∈ T (row i) → (row i, s i • x) ∈ Y) : 2 * E.card ≤ Y.card := by
  obtain ⟨j, j', hj⟩ := h.rows.exists_pair_ne
  have h1 : ({j, j'} : Finset J) ×ˢ E ⊆ Y := by
    rintro ⟨k, x⟩ hx
    have hxE := (Finset.mem_product.1 hx).2
    have h2 := hY x hxE (idl k) (by
      rw [h.s_idl, one_smul]
      exact h.sub _ (hE x hxE))
    rwa [h.s_idl, one_smul, h.row_idl] at h2
  have h2 := Finset.card_le_card h1
  rwa [Finset.card_product, Finset.card_pair hj] at h2

/-- **Statement (39).** A connected set of targets has a surplus of sources, or it has at most `N` elements, as many sources as targets,
and forms a tree with its sources. -/
theorem ShortChoices.peelable (h : ShortChoices S T row s idl W N κ) (hN : 24 * (Fintype.card ι ^ 2 + 1) ^ W ≤ N) :
    Peelable S T row s N := by
  set C := (Fintype.card ι ^ 2 + 1) ^ W with hC
  have hCpos : 0 < C := by positivity
  have hN1 : 1 ≤ N := by omega
  have hκ : κ ≤ 3 := by
    rcases h.reserved with h1 | h1
    · omega
    · exact h1.1
  refine ⟨hN1, h.source, fun E hT hne hind => ?_⟩
  have hsum := sum_deg fun q hq => ⟨h.one_le q (hT q hq), h.le_three q (hT q hq)⟩
  have hedge := edge_count h.s_idl h.edges hT
  set n₁ := (E.filter fun q => deg S row s q = 1).card with hn₁
  set n₃ := (E.filter fun q => deg S row s q = 3).card with hn₃
  set ν := (nbhd S row s E).card
  set d := ∑ q ∈ E, deg S row s q
  rcases Nat.lt_or_ge N E.card with hbig | hsmall
  · -- large sets
    left
    have h1 : N * n₁ ≤ 3 * E.card := by
      have h2 := marks_sparse (κ := κ) (R := N - 1) (idl := idl) h.s_idl hind hT (by omega) fun q hq Q hQ =>
        h.few q hq Q fun q' hq' => by
          obtain ⟨h3, g, hg, h4⟩ := hQ q' hq'
          exact ⟨h3, g, wordBall_mono (by omega) hg, h4⟩
      rw [Nat.sub_add_cancel hN1] at h2
      exact h2.trans (Nat.mul_le_mul_right _ hκ)
    have h2 : 24 * E.card ≤ N * (n₁ + n₃) := by
      set B := E.filter fun q => deg S row s q ≠ 2 with hB
      rcases B.eq_empty_or_nonempty with h0 | h0
      · exfalso
        obtain ⟨q, hq⟩ := hne
        have h3 := layer_eq_of_no_walk h.walk hT hind (Finset.singleton_subset_iff.2 hq) (Finset.singleton_nonempty q)
          fun q' hq' _ => by
            by_contra h4
            exact Finset.notMem_empty q' (h0 ▸ Finset.mem_filter.2 ⟨hq', h4⟩)
        have h4 := card_layer_le (S := S) (row := row) (s := s) (E := E) (D := {q}) W
        rw [h3, Finset.card_singleton, mul_one] at h4
        omega
      · have h3 := layer_eq_of_no_walk h.walk hT hind (Finset.filter_subset _ _) h0 fun q hq hqB => by
          by_contra h4
          exact hqB (Finset.mem_filter.2 ⟨hq, h4⟩)
        have h4 := card_layer_le (S := S) (row := row) (s := s) (E := E) (D := B) W
        rw [h3] at h4
        have h5 : B.card ≤ n₁ + n₃ := by
          refine (Finset.card_le_card fun q hq => ?_).trans (Finset.card_union_le _ _)
          obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hq
          have h8 := h.one_le q (hT q h6)
          have h9 := h.le_three q (hT q h6)
          rcases (by omega : deg S row s q = 1 ∨ deg S row s q = 3) with h10 | h10
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h6, h10⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h6, h10⟩)
        calc 24 * E.card ≤ 24 * (C * B.card) := Nat.mul_le_mul_left _ h4
          _ = 24 * C * B.card := by ring
          _ ≤ N * (n₁ + n₃) := Nat.mul_le_mul hN h5
    have h3 : 2 * N * E.card + 18 * E.card ≤ N * d := by nlinarith [congrArg (N * ·) hsum]
    have h4 : (4 * N + 1) * (2 * N * E.card + 18 * E.card) ≤ N * ((4 * N + 1 + 1) * (ν + E.card)) :=
      (Nat.mul_le_mul_left _ h3).trans ((by ring : (4 * N + 1) * (N * d) = N * ((4 * N + 1) * d)).le.trans
        (Nat.mul_le_mul_left _ hedge))
    by_contra hcon
    have h5 : (4 * N + 2) * (N * ν + 1) ≤ (4 * N + 2) * ((N + 1) * E.card) := Nat.mul_le_mul_left _ (by omega)
    have h6 : 1 ≤ E.card := hne.card_pos
    nlinarith
  · -- small sets
    have hfin : E.card + 1 ≤ ν → (N + 1) * E.card ≤ N * ν := fun h1 => by nlinarith
    by_cases hm : ∃ q ∈ E, deg S row s q = 1
    · obtain ⟨q₀, hq₀, hd₀⟩ := hm
      have hm₀ : IsMark S T row s q₀ := ⟨hT q₀ hq₀, hd₀⟩
      have h1 := h.card_of_mark hN1 hT hind hsmall hq₀ hm₀
      have h2 : n₁ ≤ κ := h.few q₀ hm₀ _ fun q hq => by
        obtain ⟨hqE, hq1⟩ := Finset.mem_filter.1 hq
        have h3 : layer S row s E {q₀} N = E :=
          layer_card_eq hind (Finset.singleton_subset_iff.2 hq₀) (Finset.singleton_nonempty _) (by omega)
        obtain ⟨g, hg, h4⟩ := coord_word (idl := idl) h.s_idl N q (h3.symm ▸ hqE)
        exact ⟨⟨hT q hqE, hq1⟩, g, wordBall_mono (by omega) hg, h4⟩
      have hν : E.card ≤ ν := by
        rcases (by omega : n₃ = 0 ∨ n₃ = 1 ∨ 2 ≤ n₃) with h3 | h3 | h3
        · -- two marks would be joined by a walk
          have h4 : ∀ q ∈ E, deg S row s q = 1 ∨ deg S row s q = 2 := fun q hq => by
            have h5 := h.one_le q (hT q hq)
            have h6 := h.le_three q (hT q hq)
            have h7 : deg S row s q ≠ 3 := fun h7 =>
              Finset.notMem_empty q (Finset.card_eq_zero.1 h3 ▸ Finset.mem_filter.2 ⟨hq, h7⟩)
            omega
          have h5 : n₁ ≤ 1 := Finset.card_le_one.2 fun q hq q' hq' => by
            obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hq
            obtain ⟨h8, h9⟩ := Finset.mem_filter.1 hq'
            refine eq_of_marks hT h.marks h4 h6 (k₀ := N) ?_ h7 h9
            rwa [layer_card_eq hind (Finset.singleton_subset_iff.2 h6) (Finset.singleton_nonempty _) (by omega)]
          omega
        · rcases h.reserved with h4 | ⟨-, h4⟩
          · omega
          · -- the target with three labels has a source that is not reserved
            by_contra hcon
            obtain ⟨q₃, hq₃⟩ := Finset.card_eq_one.1 h3
            obtain ⟨hq₃E, hq₃d⟩ := Finset.mem_filter.1 (hq₃.symm ▸ Finset.mem_singleton_self q₃ :
              q₃ ∈ E.filter fun q => deg S row s q = 3)
            obtain ⟨x, hx, hfree⟩ := h4 q₃ (hT q₃ hq₃E) hq₃d
            obtain ⟨l, y, a, b, q', hw, hq', hy0, hyl⟩ := h.branches hT hind hq₃E hq₃d (fun q hq hne => by
              have h5 := h.le_three q (hT q hq)
              have h6 : deg S row s q ≠ 3 := fun h6 =>
                hne (Finset.mem_singleton.1 (hq₃ ▸ Finset.mem_filter.2 ⟨hq, h6⟩))
              omega) (by omega) x hx
            exact hfree l y a b q' hw hq' hy0 hyl
        · omega
      rcases hν.lt_or_eq with h3 | h3
      · exact Or.inl (hfin h3)
      · exact Or.inr ⟨h3.symm, hsmall, h.forest hN1 hind hsmall hq₀ hm₀⟩
    · left
      push Not at hm
      refine hfin ?_
      have h1 : n₁ = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q hq => hm q hq)
      by_cases h3 : n₃ = 0
      · refine h.card_of_two hT hne fun q hq => ?_
        have h4 := h.one_le q (hT q hq)
        have h5 := h.le_three q (hT q hq)
        have h6 := hm q hq
        have h7 : deg S row s q ≠ 3 := fun h7 =>
          Finset.notMem_empty q (Finset.card_eq_zero.1 h3 ▸ Finset.mem_filter.2 ⟨hq, h7⟩)
        omega
      · by_contra hcon
        have h4 : (4 * N + 1) * (2 * E.card + 1) ≤ (4 * N + 1 + 1) * (2 * E.card) :=
          (Nat.mul_le_mul_left _ (by omega)).trans (hedge.trans (Nat.mul_le_mul_left _ (by omega)))
        nlinarith

/-- The matching of Lemma 9. -/
theorem ShortChoices.exists_matching (h : ShortChoices S T row s idl W N κ) (hN : 24 * (Fintype.card ι ^ 2 + 1) ^ W ≤ N) :
    ∃ P : ι → Set Z, IsRowMatching S T row s P := (h.peelable hN).exists_matching

/-- The matching of Lemma 9 with clopen pieces. -/
theorem ShortChoices.exists_clopen_matching [TopologicalSpace Z] [ContinuousConstSMul Γ Z] [T2Space Z] [RegularSpace Z] [Countable Z]
    [Countable J] (h : ShortChoices S T row s idl W N κ) (hN : 24 * (Fintype.card ι ^ 2 + 1) ^ W ≤ N) (hS : IsClopen S)
    (hT : ∀ j, IsClopen (T j)) : ∃ P : ι → Set Z, IsRowMatching S T row s P ∧ ∀ i, IsClopen (P i) :=
  (h.peelable hN).exists_clopen_matching hS hT

end Criterion

end Paper4
