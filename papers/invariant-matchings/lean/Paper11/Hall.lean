import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper 11: the weighted form of Hall's condition (proof of Lemma 5)

Let `a` and `b` be nonnegative masses with values in an ordered field on the two sides of a finite bipartite graph. If every set of left
vertices has at most the mass of its neighbors, then the left masses can be distributed along the edges so that no right vertex receives more
than its mass. All numbers stay in the field.
-/

namespace Paper11

open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {I J : Type*} [Fintype I] [Fintype J]

open Classical in
/-- The neighbors of a set of left vertices. -/
noncomputable def nbh (E : I → J → Prop) (S : Finset I) : Finset J := univ.filter fun j => ∃ i ∈ S, E i j

theorem mem_nbh {E : I → J → Prop} {S : Finset I} {j : J} : j ∈ nbh E S ↔ ∃ i ∈ S, E i j := by simp [nbh]

theorem nbh_mono (E : I → J → Prop) {S T : Finset I} (h : S ⊆ T) : nbh E S ⊆ nbh E T := fun j hj => by
  obtain ⟨i, hi, he⟩ := mem_nbh.1 hj
  exact mem_nbh.2 ⟨i, h hi, he⟩

open Classical in
theorem nbh_union (E : I → J → Prop) (S T : Finset I) : nbh E (S ∪ T) = nbh E S ∪ nbh E T := by
  ext j
  simp only [mem_nbh, mem_union]
  constructor
  · rintro ⟨i, hi | hi, h⟩
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, Or.inl hi, h⟩
    · exact ⟨i, Or.inr hi, h⟩

open Classical in
/-- **The weighted form of Hall's condition.** -/
theorem exists_flow_le (E : I → J → Prop) : ∀ (n : ℕ) (a : I → F) (b : J → F), (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    #{i | 0 < a i} + #{j | 0 < b j} ≤ n → (∀ S : Finset I, ∑ i ∈ S, a i ≤ ∑ j ∈ nbh E S, b j) →
    ∃ φ : I → J → F, (∀ i j, 0 ≤ φ i j) ∧ (∀ i j, ¬E i j → φ i j = 0) ∧ (∀ i, ∑ j, φ i j = a i) ∧ ∀ j, ∑ i, φ i j ≤ b j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b ha hb hn hall
  by_cases h0 : ∀ i, a i = 0
  · exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, fun i => by simp [h0 i], fun j => by simpa using hb j⟩
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hi₀ : 0 < a i₀ := lt_of_le_of_ne (ha i₀) (Ne.symm hi₀)
  -- a neighbor with positive mass
  obtain ⟨j₀, hj₀, hbj⟩ : ∃ j₀ ∈ nbh E {i₀}, 0 < b j₀ := by
    by_contra h
    push Not at h
    have h1 := hall {i₀}
    rw [sum_singleton, sum_eq_zero fun j hj => le_antisymm (h j hj) (hb j)] at h1
    exact absurd h1 (not_le.2 hi₀)
  have hE : E i₀ j₀ := by obtain ⟨i, hi, h⟩ := mem_nbh.1 hj₀; rwa [mem_singleton.1 hi] at h
  -- the largest amount that can be sent along the edge
  let 𝒮 : Finset (Finset I) := univ.filter fun S => i₀ ∉ S ∧ j₀ ∈ nbh E S
  let slack : Finset I → F := fun S => ∑ j ∈ nbh E S, b j - ∑ i ∈ S, a i
  obtain ⟨t, ht, hta, htb, hts, hcase⟩ : ∃ t : F, 0 ≤ t ∧ t ≤ a i₀ ∧ t ≤ b j₀ ∧ (∀ S ∈ 𝒮, t ≤ slack S) ∧
      (t = a i₀ ∨ t = b j₀ ∨ ∃ S ∈ 𝒮, t = slack S) := by
    let T : Finset F := insert (a i₀) (insert (b j₀) (𝒮.image slack))
    have hT : T.Nonempty := insert_nonempty _ _
    have hmin := T.min'_mem hT
    refine ⟨T.min' hT, ?_, T.min'_le _ (by simp [T]), T.min'_le _ (by simp [T]), fun S hS => T.min'_le _ ?_, ?_⟩
    · rcases mem_insert.1 hmin with h | h
      · rw [h]; exact hi₀.le
      rcases mem_insert.1 h with h | h
      · rw [h]; exact hbj.le
      · obtain ⟨S, -, h⟩ := mem_image.1 h
        rw [← h]; exact sub_nonneg.2 (hall S)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hS))
    · rcases mem_insert.1 hmin with h | h
      · exact Or.inl h
      rcases mem_insert.1 h with h | h
      · exact Or.inr (Or.inl h)
      · obtain ⟨S, hS, h⟩ := mem_image.1 h
        exact Or.inr (Or.inr ⟨S, hS, h.symm⟩)
  -- the remaining masses
  let a' : I → F := fun i => if i = i₀ then a i₀ - t else a i
  let b' : J → F := fun j => if j = j₀ then b j₀ - t else b j
  have ha' : ∀ i, 0 ≤ a' i := fun i => by
    by_cases h : i = i₀
    · simp only [a', h, ite_true]; linarith
    · simp only [a', h, ite_false]; exact ha i
  have hb' : ∀ j, 0 ≤ b' j := fun j => by
    by_cases h : j = j₀
    · simp only [b', h, ite_true]; linarith
    · simp only [b', h, ite_false]; exact hb j
  have hsa : ∀ S : Finset I, ∑ i ∈ S, a' i = ∑ i ∈ S, a i - if i₀ ∈ S then t else 0 := fun S => by
    have h1 : ∀ i, a' i = a i - if i = i₀ then t else 0 := fun i => by
      by_cases h : i = i₀
      · simp [a', h]
      · simp [a', h]
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, sum_ite_eq' S i₀ fun _ => t]
  have hsb : ∀ S : Finset J, ∑ j ∈ S, b' j = ∑ j ∈ S, b j - if j₀ ∈ S then t else 0 := fun S => by
    have h1 : ∀ j, b' j = b j - if j = j₀ then t else 0 := fun j => by
      by_cases h : j = j₀
      · simp [b', h]
      · simp [b', h]
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, sum_ite_eq' S j₀ fun _ => t]
  have hall' : ∀ S : Finset I, ∑ i ∈ S, a' i ≤ ∑ j ∈ nbh E S, b' j := fun S => by
    rw [hsa, hsb]
    by_cases h1 : i₀ ∈ S
    · have h2 : j₀ ∈ nbh E S := mem_nbh.2 ⟨i₀, h1, hE⟩
      rw [ite_eq_left h1, ite_eq_left h2]; linarith [hall S]
    · rw [ite_eq_right h1]
      by_cases h2 : j₀ ∈ nbh E S
      · rw [ite_eq_left h2]
        have h3 := hts S (by simp [𝒮, h1, h2])
        simp only [slack] at h3
        linarith
      · rw [ite_eq_right h2]; linarith [hall S]
  -- it is enough to distribute the remaining masses
  suffices h : ∃ φ : I → J → F, (∀ i j, 0 ≤ φ i j) ∧ (∀ i j, ¬E i j → φ i j = 0) ∧ (∀ i, ∑ j, φ i j = a' i) ∧ ∀ j, ∑ i, φ i j ≤ b' j by
    obtain ⟨φ, h1, h2, h3, h4⟩ := h
    refine ⟨fun i j => φ i j + if i = i₀ ∧ j = j₀ then t else 0, fun i j => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
    · by_cases h : i = i₀ ∧ j = j₀
      · simp only [h, and_self, ite_true]; linarith [h1 i₀ j₀]
      · simp only [h, ite_false, add_zero]; exact h1 i j
    · have h5 : ¬(i = i₀ ∧ j = j₀) := fun h => hij (h.1 ▸ h.2 ▸ hE)
      simp [h2 i j hij, h5]
    · rw [sum_add_distrib, h3]
      by_cases h : i = i₀
      · simp [a', h]
      · simp [a', h]
    · rw [sum_add_distrib]
      by_cases h : j = j₀
      · have h5 := h4 j
        simp only [b', h, ite_true] at h5
        simp only [h, and_true, sum_ite_eq', mem_univ, ite_true]
        linarith
      · have h5 := h4 j
        simp only [b', h, ite_false] at h5
        simpa [h] using h5
  -- the positive entries do not grow
  have hpa : ∀ i, 0 < a' i → 0 < a i := fun i h => by
    by_cases h1 : i = i₀
    · rw [h1]; exact hi₀
    · simpa [a', h1] using h
  have hpb : ∀ j, 0 < b' j → 0 < b j := fun j h => by
    by_cases h1 : j = j₀
    · rw [h1]; exact hbj
    · simpa [b', h1] using h
  rcases hcase with h | h | ⟨S₀, hS₀, h⟩
  · -- the left vertex is used up
    refine ih (#{i | 0 < a' i} + #{j | 0 < b' j}) (lt_of_lt_of_le (add_lt_add_of_lt_of_le (card_lt_card ?_) (card_le_card ?_)) hn) a' b' ha' hb' le_rfl hall'
    · refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun e => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hpa i hi
      · have h1 : i₀ ∈ ({i | 0 < a' i} : Finset I) := by rw [e]; simpa using hi₀
        simp [a', h] at h1
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hpb j hj
  · -- the right vertex is used up
    refine ih (#{i | 0 < a' i} + #{j | 0 < b' j}) (lt_of_lt_of_le (add_lt_add_of_le_of_lt (card_le_card ?_) (card_lt_card ?_)) hn) a' b' ha' hb' le_rfl hall'
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hpa i hi
    · refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun e => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hpb i hi
      · have h1 : j₀ ∈ ({j | 0 < b' j} : Finset J) := by rw [e]; simpa using hbj
        simp [b', h] at h1
  · -- a set of left vertices has become tight: treat it and its complement separately
    obtain ⟨hi₀S, hj₀S⟩ : i₀ ∉ S₀ ∧ j₀ ∈ nbh E S₀ := by simpa [𝒮] using hS₀
    have htight : ∑ i ∈ S₀, a' i = ∑ j ∈ nbh E S₀, b' j := by
      rw [hsa, hsb, ite_eq_right hi₀S, ite_eq_left hj₀S, h]; simp only [slack]; ring
    let a₁ : I → F := fun i => if i ∈ S₀ then a' i else 0
    let a₂ : I → F := fun i => if i ∈ S₀ then 0 else a' i
    let b₁ : J → F := fun j => if j ∈ nbh E S₀ then b' j else 0
    let b₂ : J → F := fun j => if j ∈ nbh E S₀ then 0 else b' j
    have h1 : ∃ φ : I → J → F, (∀ i j, 0 ≤ φ i j) ∧ (∀ i j, ¬E i j → φ i j = 0) ∧ (∀ i, ∑ j, φ i j = a₁ i) ∧ ∀ j, ∑ i, φ i j ≤ b₁ j := by
      refine ih (#{i | 0 < a₁ i} + #{j | 0 < b₁ j}) (lt_of_lt_of_le (add_lt_add_of_lt_of_le (card_lt_card ?_) (card_le_card ?_)) hn) a₁ b₁
        (fun i => ?_) (fun j => ?_) le_rfl fun S => ?_
      · refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun e => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hi ⊢
          by_cases h2 : i ∈ S₀
          · simp only [a₁, h2, ite_true] at hi; exact hpa i hi
          · simp [a₁, h2] at hi
        · have h1 : i₀ ∈ ({i | 0 < a₁ i} : Finset I) := by rw [e]; simpa using hi₀
          simp [a₁, hi₀S] at h1
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_cases h2 : j ∈ nbh E S₀
        · simp only [b₁, h2, ite_true] at hj; exact hpb j hj
        · simp [b₁, h2] at hj
      · by_cases h2 : i ∈ S₀
        · simp only [a₁, h2, ite_true]; exact ha' i
        · simp only [a₁, h2, ite_false]; exact le_rfl
      · by_cases h2 : j ∈ nbh E S₀
        · simp only [b₁, h2, ite_true]; exact hb' j
        · simp only [b₁, h2, ite_false]; exact le_rfl
      · simp only [a₁, b₁]
        rw [sum_ite_mem, sum_ite_mem]
        refine (hall' (S ∩ S₀)).trans (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hb' j)
        exact subset_inter (nbh_mono E inter_subset_left) (nbh_mono E inter_subset_right)
    have h2 : ∃ φ : I → J → F, (∀ i j, 0 ≤ φ i j) ∧ (∀ i j, ¬E i j → φ i j = 0) ∧ (∀ i, ∑ j, φ i j = a₂ i) ∧ ∀ j, ∑ i, φ i j ≤ b₂ j := by
      have hle : #{i | 0 < a₂ i} ≤ #{i | 0 < a i} := card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        by_cases h2 : i ∈ S₀
        · simp [a₂, h2] at hi
        · simp only [a₂, h2, ite_false] at hi; exact hpa i hi
      have hlt : #{j | 0 < b₂ j} < #{j | 0 < b j} := by
        refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun e => ?_⟩)
        · simp only [mem_filter, mem_univ, true_and] at hj ⊢
          by_cases h2 : j ∈ nbh E S₀
          · simp [b₂, h2] at hj
          · simp only [b₂, h2, ite_false] at hj; exact hpb j hj
        · have h1 : j₀ ∈ ({j | 0 < b₂ j} : Finset J) := by rw [e]; simpa using hbj
          simp [b₂, hj₀S] at h1
      refine ih (#{i | 0 < a₂ i} + #{j | 0 < b₂ j}) (lt_of_lt_of_le (add_lt_add_of_le_of_lt hle hlt) hn) a₂ b₂
        (fun i => ?_) (fun j => ?_) le_rfl fun S => ?_
      · by_cases h2 : i ∈ S₀
        · simp only [a₂, h2, ite_true]; exact le_rfl
        · simp only [a₂, h2, ite_false]; exact ha' i
      · by_cases h2 : j ∈ nbh E S₀
        · simp only [b₂, h2, ite_true]; exact le_rfl
        · simp only [b₂, h2, ite_false]; exact hb' j
      · have h3 : ∑ i ∈ S, a₂ i = ∑ i ∈ S ∪ S₀, a' i - ∑ i ∈ S₀, a' i := by
          rw [← sum_sdiff (subset_union_right : S₀ ⊆ S ∪ S₀), add_sub_cancel_right, union_sdiff_right]
          simp only [a₂]
          rw [sum_ite, sum_const_zero, zero_add, ← filter_notMem_eq_sdiff]
        have h4 : ∑ j ∈ nbh E S, b₂ j = ∑ j ∈ nbh E (S ∪ S₀), b' j - ∑ j ∈ nbh E S₀, b' j := by
          rw [nbh_union, ← sum_sdiff (subset_union_right : nbh E S₀ ⊆ nbh E S ∪ nbh E S₀), add_sub_cancel_right, union_sdiff_right]
          simp only [b₂]
          rw [sum_ite, sum_const_zero, zero_add, ← filter_notMem_eq_sdiff]
        rw [h3, h4, htight]
        linarith [hall' (S ∪ S₀)]
    obtain ⟨φ₁, h3, h4, h5, h6⟩ := h1
    obtain ⟨φ₂, h3', h4', h5', h6'⟩ := h2
    refine ⟨fun i j => φ₁ i j + φ₂ i j, fun i j => add_nonneg (h3 i j) (h3' i j), fun i j hij => by
        change φ₁ i j + φ₂ i j = 0
        rw [h4 i j hij, h4' i j hij, add_zero],
      fun i => ?_, fun j => ?_⟩
    · rw [sum_add_distrib, h5, h5']
      by_cases h7 : i ∈ S₀ <;> simp [a₁, a₂, h7]
    · rw [sum_add_distrib]
      refine (add_le_add (h6 j) (h6' j)).trans (le_of_eq ?_)
      by_cases h7 : j ∈ nbh E S₀ <;> simp [b₁, b₂, h7]

/-- With equal totals the right vertices receive exactly their masses. -/
theorem exists_flow (E : I → J → Prop) (a : I → F) (b : J → F) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (htot : ∑ i, a i = ∑ j, b j)
    (hall : ∀ S : Finset I, S.Nonempty → ∑ i ∈ S, a i ≤ ∑ j ∈ nbh E S, b j) :
    ∃ φ : I → J → F, (∀ i j, 0 ≤ φ i j) ∧ (∀ i j, ¬E i j → φ i j = 0) ∧ (∀ i, ∑ j, φ i j = a i) ∧ ∀ j, ∑ i, φ i j = b j := by
  classical
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_flow_le E _ a b ha hb le_rfl fun S => by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [sum_empty]; exact sum_nonneg fun j _ => hb j
    · exact hall S hS
  refine ⟨φ, h1, h2, h3, fun j => ?_⟩
  have h5 : ∑ j, ∑ i, φ i j = ∑ j, b j := by rw [sum_comm, ← htot]; exact sum_congr rfl fun i _ => h3 i
  exact (sum_eq_sum_iff_of_le fun j _ => h4 j).1 h5 j (mem_univ j)

end Paper11
