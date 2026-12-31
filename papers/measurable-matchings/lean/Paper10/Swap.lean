import Paper10.Turns
import Paper10.NullSets

/-!
# Paper 10: exchanging the edges on augmenting paths (Section 2)

`Used G φ m l w` is the set of the paths in `Turn G φ l w` that are augmenting for the matching `m`. On all these paths the edges
inside and outside the matching are exchanged. The new matching is `swap G φ m l w`. It covers all points that were covered before and
the two ends of each used path.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*}

/-- The paths of a turn that are augmenting for the present matching. -/
def Used (G : SimpleGraph X) (φ : X → ℝ) (m : X → X) (l : ℕ) (w : List (ℕ × ℚ × Bool)) : Set (ℕ → X) :=
  {p | p ∈ Turn G φ l w ∧ IsAugmenting G m p l}

/-- The points on the used paths. -/
def onUsed (G : SimpleGraph X) (φ : X → ℝ) (m : X → X) (l : ℕ) (w : List (ℕ × ℚ × Bool)) : Set X :=
  {v | ∃ p ∈ Used G φ m l w, ∃ i ≤ l, p i = v}

/-- The ends of the used paths. -/
def ends (G : SimpleGraph X) (φ : X → ℝ) (m : X → X) (l : ℕ) (w : List (ℕ × ℚ × Bool)) : Set X :=
  {v | ∃ p ∈ Used G φ m l w, p 0 = v ∨ p l = v}

/-- The new partner of `p i` after the exchange on the path `p`. -/
def mate (p : ℕ → X) (i : ℕ) : X := if Even i then p (i + 1) else p (i - 1)

open Classical in
/-- The matching after the exchange on all used paths. -/
noncomputable def swap (G : SimpleGraph X) (φ : X → ℝ) (m : X → X) (l : ℕ) (w : List (ℕ × ℚ × Bool)) (v : X) : X :=
  if h : ∃ p, p ∈ Used G φ m l w ∧ ∃ i, i ≤ l ∧ p i = v then mate h.choose h.choose_spec.2.choose else m v

variable {G : SimpleGraph X} {φ : X → ℝ} {m : X → X} {l : ℕ} {w : List (ℕ × ℚ × Bool)} {p p' : ℕ → X} {v : X} {i : ℕ}

theorem mate_congr (hl : Odd l) (hi : i ≤ l) (h : ∀ k ≤ l, p k = p' k) : mate p i = mate p' i := by
  unfold mate
  split_ifs with h1
  · refine h _ ?_
    rcases hi.lt_or_eq with h2 | rfl
    · exact h2
    · exact absurd h1 (Nat.not_even_iff_odd.2 hl)
  · exact h _ (by omega)

theorem swap_apply (hp : p ∈ Used G φ m l w) (hi : i ≤ l) : swap G φ m l w (p i) = mate p i := by
  have h : ∃ q, q ∈ Used G φ m l w ∧ ∃ j, j ≤ l ∧ q j = p i := ⟨p, hp, i, hi, rfl⟩
  rw [swap, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨h3, h4⟩ := h2.choose_spec
  set q := h.choose
  set j := h2.choose
  have h5 := Turn.eq h1.1 hp.1 h3 hi h4
  have h6 : j = i := hp.1.1.inj j h3 i hi ((h5 j h3).symm.trans h4)
  rw [h6]
  exact mate_congr hp.2.odd hi h5

theorem swap_of_notMem (hv : v ∉ onUsed G φ m l w) : swap G φ m l w v = m v :=
  dite_eq_right fun ⟨p, hp, i, hi, e⟩ => hv ⟨p, hp, i, hi, e⟩

/-- The index of the new partner. -/
theorem exists_mate (hl : Odd l) (hi : i ≤ l) : ∃ j ≤ l, mate p i = p j ∧ mate p j = p i ∧ (j = i + 1 ∨ i = j + 1) := by
  rw [Nat.odd_iff] at hl
  rcases Nat.even_or_odd i with h | h
  · have h1 := h
    rw [Nat.even_iff] at h1
    refine ⟨i + 1, by omega, ite_eq_left h, ?_, .inl rfl⟩
    rw [mate, ite_eq_right (by rw [Nat.even_iff]; omega)]; rfl
  · have h1 := h
    rw [Nat.odd_iff] at h1
    refine ⟨i - 1, by omega, ite_eq_right (Nat.not_even_iff_odd.2 h), ?_, .inr (by omega)⟩
    rw [mate, ite_eq_left (by rw [Nat.even_iff]; omega), Nat.sub_add_cancel (by omega)]

/-- The old partner of a point on a used path belongs to the same path. -/
theorem partner_mem_used (hm : IsMatching G m) (hv : m v ∈ onUsed G φ m l w) : v ∈ onUsed G φ m l w := by
  obtain ⟨p, hp, i, hi, e⟩ := hv
  have h1 : v = m (p i) := by rw [e, hm.invol]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact ⟨p, hp, 0, hi, by rw [h1, hp.2.left]⟩
  rcases hi.lt_or_eq with hil | rfl
  · rcases Nat.even_or_odd i with h | h
    · exact ⟨p, hp, i - 1, by omega, by rw [h1, (hp.2.path.partner hm h0 hil).2 (by simpa using h)]⟩
    · exact ⟨p, hp, i + 1, hil, by rw [h1, (hp.2.path.partner hm h0 hil).1 (by simpa using h)]⟩
  · exact ⟨p, hp, i, le_rfl, by rw [h1, hp.2.right]⟩

/-- The exchange gives a matching. -/
theorem IsMatching.swap (hm : IsMatching G m) : IsMatching G (swap G φ m l w) := by
  constructor
  · intro v
    by_cases hv : v ∈ onUsed G φ m l w
    · obtain ⟨p, hp, i, hi, rfl⟩ := hv
      obtain ⟨j, hj, h1, h2, -⟩ := exists_mate (p := p) hp.2.odd hi
      rw [swap_apply hp hi, h1, swap_apply hp hj, h2]
    · rw [swap_of_notMem hv, swap_of_notMem fun h => hv (partner_mem_used hm h), hm.invol]
  · intro v hne
    by_cases hv : v ∈ onUsed G φ m l w
    · obtain ⟨p, hp, i, hi, rfl⟩ := hv
      obtain ⟨j, hj, h1, h2, h3 | h3⟩ := exists_mate (p := p) hp.2.odd hi
      · rw [swap_apply hp hi, h1, h3]; exact hp.1.1.adj i (by omega)
      · rw [swap_apply hp hi, h1, h3]; exact (hp.1.1.adj j (by omega)).symm
    · rw [swap_of_notMem hv] at hne ⊢; exact hm.adj v hne

/-- The points on the used paths are covered. -/
theorem swap_ne (hv : v ∈ onUsed G φ m l w) : swap G φ m l w v ≠ v := by
  obtain ⟨p, hp, i, hi, rfl⟩ := hv
  obtain ⟨j, hj, h1, h2, h3⟩ := exists_mate (p := p) hp.2.odd hi
  rw [swap_apply hp hi, h1]
  intro h
  have := hp.1.1.inj j hj i hi h
  omega

theorem ends_subset : ends G φ m l w ⊆ {v | m v = v} := by
  rintro v ⟨p, hp, rfl | rfl⟩
  · exact hp.2.left
  · exact hp.2.right

/-- The ends of the used paths lie on edges. -/
theorem ends_subset_of_edges {W : Set X} (hW : ∀ x y, G.Adj x y → x ∈ W) : ends G φ m l w ⊆ W := by
  rintro v ⟨p, hp, rfl | rfl⟩
  · exact hW _ _ (hp.1.1.adj 0 hp.2.odd.pos)
  · have h := hp.1.1.adj (l - 1) (Nat.sub_one_lt hp.2.odd.pos.ne')
    rw [Nat.sub_add_cancel hp.2.odd.pos] at h
    exact hW _ _ h.symm

theorem ends_subset_onUsed : ends G φ m l w ⊆ onUsed G φ m l w := by
  rintro v ⟨p, hp, h | h⟩
  · exact ⟨p, hp, 0, Nat.zero_le l, h⟩
  · exact ⟨p, hp, l, le_rfl, h⟩

theorem Turn.congr (h : p ∈ Turn G φ l w) (hpp : ∀ i ≤ l, p i = p' i) : p' ∈ Turn G φ l w := by
  refine ⟨h.1.congr hpp, fun t ht htl => by rw [← hpp _ htl]; exact h.2.1 t ht htl, fun q hq ⟨i, hi, j, hj, e⟩ hbox k hk => ?_⟩
  rw [← hpp k hk]
  exact h.2.2 q hq ⟨i, hi, j, hj, (hpp i hi).trans e⟩ hbox k hk

theorem Used.congr (h : p ∈ Used G φ m l w) (hpp : ∀ i ≤ l, p i = p' i) : p' ∈ Used G φ m l w :=
  ⟨Turn.congr h.1 hpp, h.2.path.congr hpp, h.2.odd, by rw [← hpp 0 (Nat.zero_le l)]; exact h.2.left,
    by rw [← hpp l le_rfl]; exact h.2.right⟩

section Measurable

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {α : Type*} [MeasurableSpace α]

theorem measurable_used (hG : R.IsGraph G) (hφm : Measurable φ) (hmm : Measurable m) :
    Measurable fun p : ℕ → X => p ∈ Used G φ m l w := by
  have hp : ∀ i, Measurable fun p : ℕ → X => p i := measurable_pi_apply
  have h : (fun p : ℕ → X => p ∈ Used G φ m l w) =
      fun p => p ∈ Turn G φ l w ∧ Alt G m univ 0 p l ∧ Odd l ∧ m (p 0) = p 0 ∧ m (p l) = p l :=
    funext fun p => propext (and_congr_right fun _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩)
  rw [h]
  refine (measurable_turn hG hφm).and (Measurable.and ?_ (measurable_const.and (Measurable.and ?_ ?_)))
  · have h1 := measurable_alt (l := l) (s := 0) hG hmm (K := fun _ : Unit => univ) (measurable_const (a := True))
    exact h1.comp (measurable_const (a := ()) |>.prodMk measurable_id)
  · exact (hmm.comp (hp 0)).eq (hp 0)
  · exact (hmm.comp (hp l)).eq (hp l)

/-- A quantifier over the used paths through a given point is measurable. -/
theorem measurable_exists_used (hG : R.IsGraph G) (hφm : Measurable φ) (hmm : Measurable m) {f : α → X} (hf : Measurable f)
    {Q : α → (ℕ → X) → Prop} (hQ : Measurable fun q : α × (ℕ → X) => Q q.1 q.2)
    (hloc : ∀ a p p', Odd l → (∀ i ≤ l, p i = p' i) → Q a p → Q a p') (hQf : ∀ a p, Q a p → ∃ i ≤ l, p i = f a) :
    Measurable fun a => ∃ p ∈ Used G φ m l w, Q a p := by
  have h : (fun a => ∃ p ∈ Used G φ m l w, Q a p) =
      fun a => ∃ p : ℕ → X, (∀ i ≤ l, R.r (f a) (p i)) ∧ (p ∈ Used G φ m l w ∧ Q a p) := by
    funext a
    refine propext ⟨fun ⟨p, h1, h2⟩ => ⟨p, fun k hk => ?_, h1, h2⟩, fun ⟨p, _, h1, h2⟩ => ⟨p, h1, h2⟩⟩
    obtain ⟨i, hi, e⟩ := hQf a p h2
    exact e ▸ R.trans (R.symm (h1.1.1.rel hG hi)) (h1.1.1.rel hG hk)
  rw [h]
  refine R.measurable_exists_path (Q := fun a p => p ∈ Used G φ m l w ∧ Q a p) l hf
    (((measurable_used hG hφm hmm).comp measurable_snd).and hQ) ?_
  rintro a p p' h1 ⟨h2, h3⟩
  exact ⟨Used.congr h2 h1, hloc a p p' h2.2.odd h1 h3⟩

theorem measurableSet_onUsed (hG : R.IsGraph G) (hφm : Measurable φ) (hmm : Measurable m) : MeasurableSet (onUsed G φ m l w) := by
  have hp : ∀ i, Measurable fun q : X × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  exact (measurable_exists_used (f := fun v : X => v) (Q := fun v p => ∃ i, i ≤ l ∧ p i = v) hG hφm hmm measurable_id
    (Measurable.exists fun i => measurable_const.and ((hp i).eq measurable_fst))
    (fun a p p' _ h ⟨i, hi, e⟩ => ⟨i, hi, by rw [← h i hi, e]⟩) fun a p h => h).setOf

theorem measurableSet_ends (hG : R.IsGraph G) (hφm : Measurable φ) (hmm : Measurable m) : MeasurableSet (ends G φ m l w) := by
  have hp : ∀ i, Measurable fun q : X × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  refine (measurable_exists_used (f := fun v : X => v) (Q := fun v p => p 0 = v ∨ p l = v) hG hφm hmm measurable_id
    (((hp 0).eq measurable_fst).or ((hp l).eq measurable_fst))
    (fun a p p' _ h => ?_) fun a p h => ?_).setOf
  · rw [h 0 (Nat.zero_le l), h l le_rfl]; exact id
  · rcases h with h | h
    exacts [⟨0, Nat.zero_le l, h⟩, ⟨l, le_rfl, h⟩]

theorem measurable_swap (hG : R.IsGraph G) (hφm : Measurable φ) (hm : IsMatching G m) (hmm : Measurable m) :
    Measurable (swap G φ m l w) := by
  refine R.measurable_of_graph (hm.swap.rel hG) ?_
  have hp : ∀ i, Measurable fun q : (X × X) × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have h : (fun q : X × X => swap G φ m l w q.1 = q.2) = fun q => (∃ p ∈ Used G φ m l w, ∃ i, i ≤ l ∧ p i = q.1 ∧ mate p i = q.2) ∨
      (q.1 ∉ onUsed G φ m l w ∧ m q.1 = q.2) := by
    funext ⟨v, y⟩
    refine propext ?_
    by_cases hv : v ∈ onUsed G φ m l w
    · obtain ⟨p, hp, i, hi, rfl⟩ := hv
      constructor
      · intro h; exact .inl ⟨p, hp, i, hi, rfl, by rw [← swap_apply hp hi]; exact h⟩
      · rintro (⟨p', hp', j, hj, e, h⟩ | h)
        · change p' j = p i at e
          change swap G φ m l w (p i) = y
          rw [← e, swap_apply hp' hj]; exact h
        · exact absurd ⟨p, hp, i, hi, rfl⟩ h.1
    · constructor
      · intro h; exact .inr ⟨hv, by rw [← swap_of_notMem hv]; exact h⟩
      · rintro (⟨p', hp', j, hj, e, h⟩ | h)
        · exact absurd ⟨p', hp', j, hj, e⟩ hv
        · change swap G φ m l w v = y
          rw [swap_of_notMem hv]; exact h.2
  rw [h]
  refine Measurable.or ?_ (((measurableSet_onUsed hG hφm hmm).mem.comp measurable_fst).not.and ((hmm.comp measurable_fst).eq measurable_snd))
  refine measurable_exists_used (f := fun q : X × X => q.1) (Q := fun q p => ∃ i, i ≤ l ∧ p i = q.1 ∧ mate p i = q.2) hG hφm hmm
    measurable_fst ?_ ?_ fun a p ⟨i, hi, e, _⟩ => ⟨i, hi, e⟩
  · refine Measurable.exists fun i => measurable_const.and (((hp i).eq (measurable_fst.comp measurable_fst)).and ?_)
    refine Measurable.eq ?_ (measurable_snd.comp measurable_fst)
    unfold mate
    split_ifs
    exacts [hp _, hp _]
  · rintro a p p' hl h ⟨i, hi, e, e'⟩
    exact ⟨i, hi, by rw [← h i hi, e], by rw [← mate_congr hl hi h, e']⟩

/-- Each of the two ends of a used path sends mass to every point of the path. -/
theorem measure_onUsed_le (hG : R.IsGraph G) (hφm : Measurable φ) (hmm : Measurable m) {r : ℕ} (hr : l + 1 ≤ 2 * r) :
    μ (onUsed G φ m l w) ≤ r * μ (ends G φ m l w) := by
  classical
  have hp : ∀ i, Measurable fun q : (X × X) × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  let S : X → X → Prop := fun v e => ∃ p ∈ Used G φ m l w, (∃ i, i ≤ l ∧ p i = v) ∧ (p 0 = e ∨ p l = e)
  have hS : Measurable fun q : X × X => S q.1 q.2 := by
    refine measurable_exists_used (f := fun q : X × X => q.1)
      (Q := fun q p => (∃ i, i ≤ l ∧ p i = q.1) ∧ (p 0 = q.2 ∨ p l = q.2)) hG hφm hmm measurable_fst ?_ ?_ fun a p h => h.1
    · exact (Measurable.exists fun i => measurable_const.and ((hp i).eq (measurable_fst.comp measurable_fst))).and
        (((hp 0).eq (measurable_snd.comp measurable_fst)).or ((hp l).eq (measurable_snd.comp measurable_fst)))
    · rintro a p p' - h ⟨⟨i, hi, e⟩, h'⟩
      exact ⟨⟨i, hi, by rw [← h i hi, e]⟩, by rw [← h 0 (Nat.zero_le l), ← h l le_rfl]; exact h'⟩
  have hSr : ∀ v e, S v e → R.r v e := by
    rintro v e ⟨p, hp, ⟨i, hi, rfl⟩, rfl | rfl⟩
    · exact R.symm (hp.1.1.rel hG hi)
    · exact R.trans (R.symm (hp.1.1.rel hG hi)) (hp.1.1.rel hG le_rfl)
  have h := R.mul_measure_le hS hSr (measurableSet_onUsed (l := l) (w := w) hG hφm hmm) (measurableSet_ends (l := l) (w := w) hG hφm hmm)
    (a := 2) (b := 2 * r) ?_ ?_
  · rw [mul_assoc] at h
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h
  · -- the two ends
    rintro v ⟨p, hp, i, hi, rfl⟩
    have h1 : ({p 0, p l} : Set X) ⊆ {y | S (p i) y ∧ y ∈ ends G φ m l w} := by
      rintro y (rfl | rfl)
      · exact ⟨⟨p, hp, ⟨i, hi, rfl⟩, .inl rfl⟩, p, hp, .inl rfl⟩
      · exact ⟨⟨p, hp, ⟨i, hi, rfl⟩, .inr rfl⟩, p, hp, .inr rfl⟩
    have h2 : p 0 ≠ p l := fun e => absurd (hp.1.1.inj 0 (Nat.zero_le l) l le_rfl e) hp.2.odd.pos.ne
    have h3 := encard_le_encard h1
    rw [encard_pair h2] at h3
    exact_mod_cast ENat.toENNReal_le.2 h3
  · -- at most `l + 1` points
    rintro e ⟨p, hp, he⟩
    have h1 : {x | S x e ∧ x ∈ onUsed G φ m l w} ⊆ p '' Iic l := by
      rintro x ⟨⟨p', hp', ⟨i, hi, rfl⟩, he'⟩, -⟩
      obtain ⟨a, ha, hae⟩ : ∃ a ≤ l, p a = e := by
        rcases he with h | h
        exacts [⟨0, Nat.zero_le l, h⟩, ⟨l, le_rfl, h⟩]
      obtain ⟨b, hb, hbe⟩ : ∃ b ≤ l, p' b = e := by
        rcases he' with h | h
        exacts [⟨0, Nat.zero_le l, h⟩, ⟨l, le_rfl, h⟩]
      exact ⟨i, hi, Turn.eq hp.1 hp'.1 ha hb (hae.trans hbe.symm) i hi⟩
    have h2 : {x | S x e ∧ x ∈ onUsed G φ m l w}.encard ≤ (l + 1 : ℕ) := by
      refine (encard_le_encard h1).trans ((encard_image_le _ _).trans ?_)
      rw [(finite_Iic l).encard_eq_coe_toFinset_card]
      simp
    calc ({x | S x e ∧ x ∈ onUsed G φ m l w}.encard : ℝ≥0∞) ≤ ((l + 1 : ℕ) : ℕ∞) := ENat.toENNReal_le.2 h2
      _ = ((l + 1 : ℕ) : ℝ≥0∞) := rfl
      _ ≤ ((2 * r : ℕ) : ℝ≥0∞) := by exact_mod_cast hr
      _ = 2 * r := by push_cast; rfl

end Measurable

end Paper10
