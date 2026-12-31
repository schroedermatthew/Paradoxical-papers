import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases

/-!
# Paper 4: runs along the orbits of one motion (Section 6.2)

Let `b` be an element of a group that acts on `X`, and let `Y` be a finite subset of `X`. We walk along the orbits
of `b`. The point `x ∈ Y` is an *end* of `Y` if `b • x` does not belong to `Y`. Up to infinite orbits, ends count the
runs of consecutive points of `Y`. All counts in Section 6 go through ends, so runs never have to be named.
-/

namespace Paper4

variable {Λ X : Type*} [Group Λ] [MulAction Λ X]

open Classical in
/-- The ends of `Y` with respect to `b`. -/
noncomputable def runEnds (b : Λ) (Y : Finset X) : Finset X := Y.filter fun x => b • x ∉ Y

theorem mem_runEnds {b : Λ} {Y : Finset X} {x : X} : x ∈ runEnds b Y ↔ x ∈ Y ∧ b • x ∉ Y := by
  classical
  simp [runEnds]

open Classical in
theorem card_links (b : Λ) (Y : Finset X) :
    (Y.filter fun x => b • x ∈ Y).card + (runEnds b Y).card = Y.card :=
  Finset.card_filter_add_card_filter_not _

/-- There are as many ends in the opposite direction. -/
theorem card_ends_inv (b : Λ) (Y : Finset X) : (runEnds b⁻¹ Y).card = (runEnds b Y).card := by
  classical
  have h1 := card_links b Y
  have h2 := card_links b⁻¹ Y
  have h3 : (Y.filter fun x => b⁻¹ • x ∈ Y).card = (Y.filter fun x => b • x ∈ Y).card := by
    refine Finset.card_bij' (fun x _ => b⁻¹ • x) (fun x _ => b • x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, by rw [smul_inv_smul]; exact hx.1⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, by rw [inv_smul_smul]; exact hx.1⟩
    · exact fun x _ => smul_inv_smul b x
    · exact fun x _ => inv_smul_smul b x
  omega

/-- Two points of `A` with fewer than `M` steps between them are separated by a point outside `Y`. -/
def Sparse (b : Λ) (M : ℕ) (A : Set X) (Y : Finset X) : Prop :=
  ∀ a ∈ A, ∀ l : ℕ, 0 < l → l < M → b ^ l • a ∈ A → ∃ i, 0 < i ∧ i < l ∧ b ^ i • a ∉ Y

theorem pow_smul_eq {b : Λ} {i i' : ℕ} (h : i ≤ i') {a a' : X} (e : b ^ i • a = b ^ i' • a') :
    a = b ^ (i' - i) • a' := by
  have h1 : b ^ i' = b ^ i * b ^ (i' - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [h1, mul_smul] at e
  exact smul_left_cancel _ e

theorem Sparse.inv {b : Λ} {M : ℕ} {A : Set X} {Y : Finset X} (h : Sparse b M A Y) : Sparse b⁻¹ M A Y := by
  intro a ha l hl hlM hal
  have e : b ^ l • b⁻¹ ^ l • a = a := by rw [inv_pow, smul_inv_smul]
  obtain ⟨i, h1, h2, h3⟩ := h _ hal l hl hlM (by rw [e]; exact ha)
  refine ⟨l - i, by omega, by omega, fun h4 => h3 ?_⟩
  have h5 : b ^ i • b⁻¹ ^ l • a = b⁻¹ ^ (l - i) • a := by
    rw [← mul_smul]
    congr 1
    rw [inv_pow, inv_pow, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← pow_add]
    congr 1
    omega
  rw [h5]
  exact h4

theorem Sparse.eq_of_segments {b : Λ} {M : ℕ} {A : Set X} {Y : Finset X} (h : Sparse b M A Y) {a a' : X}
    (ha : a ∈ A) (ha' : a' ∈ A) {i i' : ℕ} (hi : i < M) (hi' : i' < M) (hs : ∀ l ≤ i, b ^ l • a ∈ Y)
    (hs' : ∀ l ≤ i', b ^ l • a' ∈ Y) (e : b ^ i • a = b ^ i' • a') : a = a' ∧ i = i' := by
  wlog hii : i ≤ i' generalizing a a' i i'
  · obtain ⟨h1, h2⟩ := this ha' ha hi' hi hs' hs e.symm (by omega)
    exact ⟨h1.symm, h2.symm⟩
  have h1 := pow_smul_eq hii e
  rcases Nat.eq_zero_or_pos (i' - i) with h2 | h2
  · rw [h2, pow_zero, one_smul] at h1
    exact ⟨h1, by omega⟩
  · obtain ⟨l, _, h4, h5⟩ := h a' ha' _ h2 (by omega) (by rw [← h1]; exact ha)
    exact absurd (hs' l (by omega)) h5

open Classical in
/-- Points of a sparse set with `M` consecutive points of `Y` after them. -/
theorem Sparse.card_segments {b : Λ} {M : ℕ} {A : Set X} {Y : Finset X} (h : Sparse b M A Y) :
    M * (Y.filter fun a => a ∈ A ∧ ∀ i < M, b ^ i • a ∈ Y).card ≤ Y.card := by
  have h1 : ((Finset.range M) ×ˢ (Y.filter fun a => a ∈ A ∧ ∀ i < M, b ^ i • a ∈ Y)).card ≤ Y.card := by
    refine Finset.card_le_card_of_injOn (fun p => b ^ p.1 • p.2) ?_ ?_
    · rintro ⟨i, a⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      exact (Finset.mem_filter.1 h2).2.2 i (Finset.mem_range.1 h1)
    · rintro ⟨i, a⟩ hp ⟨i', a'⟩ hp' e
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h1', h2'⟩ := Finset.mem_product.1 hp'
      have h3 := (Finset.mem_filter.1 h2).2
      have h3' := (Finset.mem_filter.1 h2').2
      have h4 := Finset.mem_range.1 h1
      have h4' := Finset.mem_range.1 h1'
      change i < M at h4
      change i' < M at h4'
      obtain ⟨e1, e2⟩ := h.eq_of_segments h3.1 h3'.1 h4 h4' (fun l hl => h3.2 l (by omega))
        (fun l hl => h3'.2 l (by omega)) e
      exact Prod.ext e2 e1
  rwa [Finset.card_product, Finset.card_range] at h1

/-- The walk from `a` leaves `Y` for the first time after the point `b ^ i • a`. -/
theorem exists_end {b : Λ} {Y : Finset X} {a : X} (ha : a ∈ Y) {N : ℕ} (hN : ∃ i < N, b ^ i • a ∉ Y) :
    ∃ i, i + 1 < N ∧ (∀ l ≤ i, b ^ l • a ∈ Y) ∧ b ^ i • a ∈ runEnds b Y := by
  classical
  have h1 : ∃ i, b ^ i • a ∉ Y := by
    obtain ⟨i, _, hi⟩ := hN
    exact ⟨i, hi⟩
  have h2 : Nat.find h1 ≠ 0 := by
    intro h3
    have h4 := Nat.find_spec h1
    rw [h3, pow_zero, one_smul] at h4
    exact h4 ha
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 : ∀ l ≤ i, b ^ l • a ∈ Y := fun l hl => not_not.1 (Nat.find_min h1 (m := l) (by omega))
  refine ⟨i, ?_, h3, mem_runEnds.2 ⟨h3 i le_rfl, ?_⟩⟩
  · obtain ⟨k, hk, hk'⟩ := hN
    have := Nat.find_min' h1 hk'
    omega
  · have h4 := Nat.find_spec h1
    rw [hi, Nat.succ_eq_add_one, pow_succ', mul_smul] at h4
    exact h4

/-- The points that can be reached from `A` inside `Y` in fewer than `M` steps, in one of the two directions. -/
def Near (b : Λ) (M : ℕ) (A : Set X) (Y : Finset X) (x : X) : Prop :=
  ∃ a ∈ A, ∃ l < M, ((∀ i ≤ l, b ^ i • a ∈ Y) ∧ x = b ^ l • a) ∨ ((∀ i ≤ l, b⁻¹ ^ i • a ∈ Y) ∧ x = b⁻¹ ^ l • a)

open Classical in
/-- **Points of a sparse set (inequality (30)).** Up to `|Y| / M` of them, they lead to different ends of `Y`. -/
theorem Sparse.card_le {b : Λ} {M : ℕ} {A : Set X} {Y : Finset X} (h : Sparse b M A Y) :
    M * (Y.filter fun a => a ∈ A).card ≤ M * ((runEnds b Y).filter fun x => Near b M A Y x).card + Y.card := by
  have h1 := h.card_segments
  set A₁ := Y.filter fun a => a ∈ A ∧ ∀ i < M, b ^ i • a ∈ Y with hA₁
  set A₂ := Y.filter fun a => a ∈ A ∧ ¬ ∀ i < M, b ^ i • a ∈ Y with hA₂
  have h2 : (Y.filter fun a => a ∈ A).card ≤ A₁.card + A₂.card := by
    refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_union_le A₁ A₂)
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha
    by_cases h5 : ∀ i < M, b ^ i • a ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h3, h4, h5⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, h4, h5⟩)
  have h3 : ∀ a ∈ A₂, ∃ i, i + 1 < M ∧ (∀ l ≤ i, b ^ l • a ∈ Y) ∧ b ^ i • a ∈ runEnds b Y := fun a ha => by
    obtain ⟨h4, _, h5⟩ := Finset.mem_filter.1 ha
    push Not at h5
    exact exists_end h4 h5
  choose! i hi1 hi2 hi3 using h3
  have h4 : A₂.card ≤ ((runEnds b Y).filter fun x => Near b M A Y x).card := by
    refine Finset.card_le_card_of_injOn (fun a => b ^ i a • a) (fun a ha => ?_) fun a ha a' ha' e => ?_
    · have h5 := (Finset.mem_filter.1 ha).2.1
      have h6 := hi1 a ha
      exact Finset.mem_filter.2 ⟨hi3 a ha, a, h5, i a, by omega, Or.inl ⟨hi2 a ha, rfl⟩⟩
    · have h6 := hi1 a ha
      have h6' := hi1 a' ha'
      exact (h.eq_of_segments (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 ha').2.1 (by omega) (by omega)
        (hi2 a ha) (hi2 a' ha') e).1
  calc M * (Y.filter fun a => a ∈ A).card ≤ M * (A₁.card + A₂.card) := Nat.mul_le_mul_left _ h2
    _ = M * A₁.card + M * A₂.card := mul_add _ _ _
    _ ≤ Y.card + M * ((runEnds b Y).filter fun x => Near b M A Y x).card :=
        Nat.add_le_add h1 (Nat.mul_le_mul_left _ h4)
    _ = _ := add_comm _ _

/-- The same bound for any finite part of the sparse set. -/
theorem Sparse.card_le_ends {b : Λ} {M : ℕ} {A : Set X} {Y : Finset X} (h : Sparse b M A Y) {s : Finset X}
    (hs : ∀ x ∈ s, x ∈ Y ∧ x ∈ A) : M * s.card ≤ M * (runEnds b Y).card + Y.card := by
  classical
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card fun x hx => Finset.mem_filter.2 (hs x hx))).trans
    (h.card_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)) _))

open Classical in
/-- **Removing the neighborhoods of a sparse set.** The new ends are at most `|Y| / M` in number. -/
theorem Sparse.card_ends_filter {b : Λ} {M : ℕ} (hM : 2 ≤ M) {A : Set X} {Y : Finset X} (h : Sparse b M A Y) :
    M * (runEnds b (Y.filter fun x => ¬ Near b M A Y x)).card ≤
      M * ((runEnds b Y).filter fun x => ¬ Near b M A Y x).card + Y.card := by
  have h1 := h.inv.card_segments
  set A₁ := Y.filter fun a => a ∈ A ∧ ∀ i < M, b⁻¹ ^ i • a ∈ Y with hA₁
  have h2 : (runEnds b (Y.filter fun x => ¬ Near b M A Y x)).card ≤
      ((runEnds b Y).filter fun x => ¬ Near b M A Y x).card + (A₁.image fun a => b⁻¹ ^ M • a).card := by
    refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨h3, h4⟩ := mem_runEnds.1 hx
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h3
    by_cases h7 : b • x ∈ Y
    · have h8 : Near b M A Y (b • x) := by
        by_contra h9
        exact h4 (Finset.mem_filter.2 ⟨h7, h9⟩)
      refine Finset.mem_union_right _ ?_
      obtain ⟨a, ha, l, hl, h9 | h9⟩ := h8
      · -- the walk in the direction of `b` passes through `x` or starts right after it
        exfalso
        apply h6
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · have h10 : b • x = a := by simpa using h9.2
          refine ⟨a, ha, 1, by omega, Or.inr ⟨fun i hi => ?_, ?_⟩⟩
          · interval_cases i
            · simpa using h9.1 0 le_rfl
            · rw [pow_one, ← h10, inv_smul_smul]
              exact h5
          · rw [pow_one, ← h10, inv_smul_smul]
        · refine ⟨a, ha, l - 1, by omega, Or.inl ⟨fun i hi => h9.1 i (by omega), ?_⟩⟩
          have h10 := h9.2
          have h11 : b ^ l = b * b ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel hl0]
          rw [h11, mul_smul] at h10
          exact smul_left_cancel _ h10
      · -- the walk in the direction of `b⁻¹` ends right before `x`
        have h10 : x = b⁻¹ ^ (l + 1) • a := by
          rw [pow_succ', mul_smul, ← h9.2, inv_smul_smul]
        have h11 : l + 1 = M := by
          by_contra h12
          refine h6 ⟨a, ha, l + 1, by omega, Or.inr ⟨fun i hi => ?_, h10⟩⟩
          rcases Nat.lt_or_ge i (l + 1) with h13 | h13
          · exact h9.1 i (by omega)
          · have h14 : i = l + 1 := by omega
            rw [h14, ← h10]
            exact h5
        refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨by simpa using h9.1 0 (Nat.zero_le _), ha,
          fun i hi => h9.1 i (by omega)⟩, ?_⟩
        rw [← h11, ← h10]
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_runEnds.2 ⟨h5, h7⟩, h6⟩)
  have h3 : (A₁.image fun a => b⁻¹ ^ M • a).card ≤ A₁.card := Finset.card_image_le
  calc M * (runEnds b (Y.filter fun x => ¬ Near b M A Y x)).card
      ≤ M * (((runEnds b Y).filter fun x => ¬ Near b M A Y x).card + A₁.card) :=
        Nat.mul_le_mul_left _ (h2.trans (Nat.add_le_add_left h3 _))
    _ = M * ((runEnds b Y).filter fun x => ¬ Near b M A Y x).card + M * A₁.card := mul_add _ _ _
    _ ≤ _ := Nat.add_le_add_left h1 _

/-- Points of `Y` in different infinite orbits of `b` lead to different ends. -/
theorem card_le_ends {b : Λ} {Y D : Finset X} (hD : D ⊆ Y) (hinf : ∀ x ∈ D, ∀ i : ℤ, b ^ i • x = x → i = 0)
    (hdiff : ∀ x ∈ D, ∀ y ∈ D, ∀ i : ℤ, b ^ i • x = y → x = y) : D.card ≤ (runEnds b Y).card := by
  classical
  have h1 : ∀ a ∈ D, ∃ i, b ^ i • a ∈ runEnds b Y := fun a ha => by
    have h2 : ∃ i < Y.card + 1, b ^ i • a ∉ Y := by
      by_contra h3
      push Not at h3
      have h4 : ((Finset.range (Y.card + 1)).image fun i => b ^ i • a).card ≤ Y.card :=
        Finset.card_le_card (Finset.image_subset_iff.2 fun i hi => h3 i (Finset.mem_range.1 hi))
      rw [Finset.card_image_of_injOn, Finset.card_range] at h4
      · omega
      · intro i _ i' _ e
        have h5 : b ^ ((i : ℤ) - i') • a = a := by
          rw [sub_eq_neg_add, zpow_add, zpow_neg, mul_smul, inv_smul_eq_iff, zpow_natCast, zpow_natCast]
          exact e
        have := hinf a ha _ h5
        omega
    obtain ⟨i, _, _, h3⟩ := exists_end (hD ha) h2
    exact ⟨i, h3⟩
  choose! i hi using h1
  refine Finset.card_le_card_of_injOn (fun a => b ^ i a • a) hi fun a ha a' ha' e => ?_
  refine hdiff a ha a' ha' ((i a : ℤ) - i a') ?_
  have e' : b ^ i a • a = b ^ i a' • a' := e
  rw [sub_eq_neg_add, zpow_add, zpow_neg, mul_smul, inv_smul_eq_iff, zpow_natCast, zpow_natCast]
  exact e'

open Classical in
/-- If every walk of `L` steps meets `G`, then `G` and the ends make up a fixed share of `Y`. -/
theorem card_le_mul_good {b : Λ} {Y D : Finset X} (hD : D ⊆ Y) {L : ℕ} {G : Set X}
    (hG : ∀ y ∈ D, ∃ i < L, b ^ i • y ∈ G) (hDb : ∀ y ∈ D, ∀ i : ℕ, b ^ i • y ∈ Y → b ^ i • y ∈ D) :
    D.card ≤ L * ((D.filter fun y => y ∈ G).card + (runEnds b Y).card) := by
  have h1 : D ⊆ ((Finset.range L) ×ˢ ((D.filter fun y => y ∈ G) ∪ runEnds b Y)).image fun p => (b ^ p.1)⁻¹ • p.2 := by
    intro y hy
    obtain ⟨i, hi, hiG⟩ := hG y hy
    by_cases h2 : ∀ l ≤ i, b ^ l • y ∈ Y
    · refine Finset.mem_image.2 ⟨(i, b ^ i • y), Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
        Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hDb y hy i (h2 i le_rfl), hiG⟩)⟩, inv_smul_smul _ _⟩
    · push Not at h2
      obtain ⟨l, hl, hl'⟩ := h2
      obtain ⟨k, hk, _, hk'⟩ := exists_end (hD hy) ⟨l, Nat.lt_succ_of_le hl, hl'⟩
      exact Finset.mem_image.2 ⟨(k, b ^ k • y), Finset.mem_product.2 ⟨Finset.mem_range.2 (by change k < L; omega),
        Finset.mem_union_right _ hk'⟩, inv_smul_smul _ _⟩
  calc D.card ≤ _ := Finset.card_le_card h1
    _ ≤ _ := Finset.card_image_le
    _ = L * ((D.filter fun y => y ∈ G) ∪ runEnds b Y).card := by rw [Finset.card_product, Finset.card_range]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)

end Paper4
