import Paper11.Charge
import Paper11.Divisible
import Paper11.DSpace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Paper 11, Lemma 6, part 2 (Section 5): the rational measure on the cycles

A clopen subset of `D` is determined by finitely many coordinates of the code. So on a long cycle it selects a fixed finite list of positions near
the two marked points, together with all other positions or none of them. The number of the selected points is eventually a linear function of the
index. If each point of the cycle with the index `n` has the mass `m n`, and `∑ m n` and `∑ (n + 2) m n` are rational, then all clopen sets have
rational mass.
-/

namespace Paper11

open Set Function Filter Topology

namespace D

/-- A clopen set is determined by the kinds of finitely many iterates. -/
theorem exists_window {U : Set D} (hU : IsClopen U) : ∃ w : ℕ, ∀ u v : D, (∀ k : ℤ, |k| ≤ w → code u k = code v k) → (u ∈ U ↔ v ∈ U) := by
  -- at each point some window suffices
  have h1 : ∀ u : D, ∃ w : ℕ, ∀ v : D, (∀ k : ℤ, |k| ≤ w → code v k = code u k) → (v ∈ U ↔ u ∈ U) := fun u => by
    by_contra hcon
    push Not at hcon
    choose v hv hv' using hcon
    have h2 : Tendsto v atTop (𝓝 u) := tendsto_iff.2 fun k => by
      filter_upwards [eventually_ge_atTop k.natAbs] with n hn
      exact hv n k (by rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
    by_cases hu : u ∈ U
    · obtain ⟨n, hn⟩ := (h2.eventually (hU.2.mem_nhds hu)).exists
      rcases hv' n with h3 | h3
      · exact h3.2 hu
      · exact h3.1 hn
    · obtain ⟨n, hn⟩ := (h2.eventually (hU.compl.2.mem_nhds hu)).exists
      rcases hv' n with h3 | h3
      · exact hn h3.1
      · exact hu h3.2
  choose w hw using h1
  have h2 : ∀ u : D, IsOpen {v | ∀ k : ℤ, |k| ≤ w u → code v k = code u k} := fun u => by
    have h3 : {v | ∀ k : ℤ, |k| ≤ w u → code v k = code u k} = ⋂ k ∈ {k : ℤ | |k| ≤ w u}, {v | code v k = code u k} := by ext; simp
    rw [h3]
    refine Finite.isOpen_biInter ((Set.finite_Icc (-(w u : ℤ)) (w u)).subset fun k hk => abs_le.1 hk) fun k _ => ?_
    exact (isOpen_discrete {code u k}).preimage (continuous_code k)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ h2 fun u _ => mem_iUnion.2 ⟨u, fun _ _ => rfl⟩
  refine ⟨t.sup w, fun u v huv => ?_⟩
  obtain ⟨u₀, hu₀, h3⟩ := mem_iUnion₂.1 (ht (mem_univ u))
  have h4 : ∀ k : ℤ, |k| ≤ w u₀ → code v k = code u₀ k := fun k hk => by
    rw [← h3 k hk]
    exact (huv k (hk.trans (by exact_mod_cast Finset.le_sup hu₀))).symm
  exact (hw u₀ u h3).trans (hw u₀ v h4).symm

/-- The number of the points of the cycle `n` in the set `U`. -/
noncomputable def cnt (n : ℕ) (U : Set D) : ℕ := {j : ZMod (2 * (n + 2)) | cyc n j ∈ U}.ncard

theorem cnt_union (n : ℕ) {U V : Set D} (h : Disjoint U V) : cnt n (U ∪ V) = cnt n U + cnt n V :=
  ncard_union_eq (s := {j : ZMod (2 * (n + 2)) | cyc n j ∈ U}) (t := {j | cyc n j ∈ V})
    (disjoint_left.2 fun _ hj hj' => disjoint_left.1 h hj hj') (toFinite _) (toFinite _)

/-- The rotation of the cycles does not change the number. -/
theorem cnt_shift (n : ℕ) (k : ℤ) (U : Set D) : cnt n (shift k ⁻¹' U) = cnt n U :=
  ncard_preimage_of_injective_subset_range (f := fun j : ZMod (2 * (n + 2)) => j + k) (s := {j | cyc n j ∈ U}) (add_left_injective _)
    fun j _ => ⟨j - k, sub_add_cancel j _⟩

/-- On long cycles the number of the selected points is a linear function of the index. -/
theorem exists_cnt_eq {U : Set D} (hU : IsClopen U) : ∃ (n₀ : ℕ) (a b : ℤ), ∀ n ≥ n₀, (cnt n U : ℤ) = a + b * (n + 2) := by
  classical
  obtain ⟨w, hw⟩ := exists_window hU
  let W : Finset ℤ := Finset.Icc (-(w : ℤ)) w
  have hWa : ∀ i, i ∈ W ↔ |i| ≤ w := fun i => by rw [Finset.mem_Icc, abs_le]
  let S₀ := W.filter fun i => line false i ∈ U
  let S₁ := W.filter fun i => line true i ∈ U
  refine ⟨2 * w, S₀.card + S₁.card - (if inf ∈ U then 2 * (2 * w + 1) else 0), if inf ∈ U then 2 else 0, fun n hn => ?_⟩
  let f : ℤ → ZMod (2 * (n + 2)) := fun i => i
  let g : ℤ → ZMod (2 * (n + 2)) := fun i => ((n + 2 : ℕ) : ZMod (2 * (n + 2))) + i
  have hlt : ∀ i ∈ W, ∀ i' ∈ W, |i - i'| < (n : ℤ) + 2 := fun i hi i' hi' => by
    rw [Finset.mem_Icc] at hi hi'
    rw [abs_lt]
    omega
  have hf : Set.InjOn f W := fun i hi i' hi' h => by
    have h1 : ((i - i' : ℤ) : ZMod (2 * (n + 2))) = 0 := by rw [Int.cast_sub]; exact sub_eq_zero.2 h
    exact sub_eq_zero.1 ((intCast_eq_zero_of_lt (hlt i hi i' hi')).1 h1)
  have hg : Set.InjOn g W := fun i hi i' hi' h => hf hi hi' (add_left_cancel h)
  have hfg : ∀ i ∈ W, ∀ i' ∈ W, f i ≠ g i' := fun i hi i' hi' h => by
    refine intCast_ne_half (hlt i hi i' hi') ?_
    rw [Int.cast_sub, sub_eq_iff_eq_add]; exact h
  -- membership of the points of the cycle
  have h1 : ∀ i ∈ W, (cyc n (f i) ∈ U ↔ line false i ∈ U) := fun i hi => hw _ _ fun k hk => code_first (by
    rw [Finset.mem_Icc] at hi
    rw [abs_le] at hk
    rw [abs_lt]
    omega)
  have h2 : ∀ i ∈ W, (cyc n (g i) ∈ U ↔ line true i ∈ U) := fun i hi => hw _ _ fun k hk => code_second (by
    rw [Finset.mem_Icc] at hi
    rw [abs_le] at hk
    rw [abs_lt]
    omega)
  have h3 : ∀ j, j ∉ W.image f → j ∉ W.image g → (cyc n j ∈ U ↔ inf ∈ U) := fun j hj hj' => hw _ _ fun k hk => by
    have hk' : -k ∈ W := by rw [hWa, abs_neg]; exact hk
    rw [code_cyc, code_inf]
    rw [ite_eq_right fun h => hj (Finset.mem_image.2 ⟨-k, hk', by simp only [f, Int.cast_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩)]
    rw [ite_eq_right fun h => hj' (Finset.mem_image.2 ⟨-k, hk', by simp only [g, Int.cast_neg]; rw [← h]; ring⟩)]
  let R : Finset (ZMod (2 * (n + 2))) := Finset.univ \ (W.image f ∪ W.image g)
  have h4 : {j : ZMod (2 * (n + 2)) | cyc n j ∈ U} = ((S₀.image f ∪ S₁.image g) ∪ if inf ∈ U then R else ∅ : Finset (ZMod (2 * (n + 2)))) := by
    ext j
    simp only [mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    constructor
    · intro hj
      by_cases hj0 : j ∈ W.image f
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj0
        exact Or.inl (Or.inl (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hi, (h1 i hi).1 hj⟩)))
      by_cases hj1 : j ∈ W.image g
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj1
        exact Or.inl (Or.inr (Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hi, (h2 i hi).1 hj⟩)))
      · rw [ite_eq_left ((h3 j hj0 hj1).1 hj)]
        exact Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, by rw [Finset.mem_union]; exact fun h => h.elim hj0 hj1⟩)
    · rintro ((hj | hj) | hj)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
        exact (h1 i hi1).2 hi2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
        exact (h2 i hi1).2 hi2
      · by_cases h : inf ∈ U
        · rw [ite_eq_left h] at hj
          have h5 := (Finset.mem_sdiff.1 hj).2
          rw [Finset.mem_union, not_or] at h5
          exact (h3 j h5.1 h5.2).2 h
        · rw [ite_eq_right h] at hj
          exact absurd hj (Finset.notMem_empty j)
  have hS₀ : (S₀ : Set ℤ) ⊆ W := Finset.coe_subset.2 (Finset.filter_subset _ _)
  have hS₁ : (S₁ : Set ℤ) ⊆ W := Finset.coe_subset.2 (Finset.filter_subset _ _)
  have h5 : Disjoint (S₀.image f) (S₁.image g) := Finset.disjoint_left.2 fun j hj hj' => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨i', hi', h⟩ := Finset.mem_image.1 hj'
    exact hfg i (hS₀ hi) i' (hS₁ hi') h.symm
  have h6 : Disjoint (W.image f) (W.image g) := Finset.disjoint_left.2 fun j hj hj' => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨i', hi', h⟩ := Finset.mem_image.1 hj'
    exact hfg i hi i' hi' h.symm
  have hWc : W.card = 2 * w + 1 := by
    rw [Int.card_Icc]; omega
  have hR : R.card = 2 * (n + 2) - 2 * (2 * w + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, Finset.card_union_of_disjoint h6,
      Finset.card_image_of_injOn hf, Finset.card_image_of_injOn hg, hWc]
    omega
  have h7 : Disjoint (S₀.image f ∪ S₁.image g) (if inf ∈ U then R else ∅) := by
    by_cases h : inf ∈ U
    · rw [ite_eq_left h]
      refine Finset.disjoint_left.2 fun j hj hj' => (Finset.mem_sdiff.1 hj').2 ?_
      exact Finset.union_subset_union (Finset.image_subset_image (Finset.filter_subset _ _)) (Finset.image_subset_image (Finset.filter_subset _ _)) hj
    · rw [ite_eq_right h]; exact Finset.disjoint_empty_right _
  rw [cnt, h4, ncard_coe_finset, Finset.card_union_of_disjoint h7, Finset.card_union_of_disjoint h5, Finset.card_image_of_injOn (hf.mono hS₀),
    Finset.card_image_of_injOn (hg.mono hS₁)]
  by_cases h : inf ∈ U
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, hR]
    push_cast [Nat.cast_sub (show 2 * (2 * w + 1) ≤ 2 * (n + 2) by omega)]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    simp

end D

/-- Positive rational masses of the points of the cycles with rational sums `∑ m n` and `∑ (n + 2) m n`. -/
structure Weights where
  m : ℕ → ℚ
  pos : ∀ n, 0 < m n
  M₀ : ℚ
  M₁ : ℚ
  hasSum_zero : HasSum (fun n => (m n : ℝ)) M₀
  hasSum_one : HasSum (fun n => (m n : ℝ) * (n + 2)) M₁

namespace Weights

open D

variable (w : Weights)

/-- The mass of a clopen set is rational. -/
theorem exists_hasSum {U : Set D} (hU : IsClopen U) : ∃ q : ℚ, HasSum (fun n => (w.m n : ℝ) * cnt n U) q := by
  obtain ⟨n₀, a, b, h⟩ := exists_cnt_eq hU
  have h1 : HasSum (fun n => (w.m n : ℝ) * (a + b * (n + 2))) (w.M₀ * a + w.M₁ * b) := by
    have h2 := (w.hasSum_zero.mul_right (a : ℝ)).add (w.hasSum_one.mul_right (b : ℝ))
    have h3 : (fun n => (w.m n : ℝ) * (a + b * (n + 2))) = fun n => (w.m n : ℝ) * a + (w.m n : ℝ) * (n + 2) * b := funext fun n => by ring
    rw [h3]; exact h2
  -- the finitely many short cycles change the sum by a rational number
  have h4 : HasSum (fun n => (w.m n : ℝ) * cnt n U - (w.m n : ℝ) * (a + b * (n + 2)))
      (∑ n ∈ Finset.range n₀, ((w.m n : ℝ) * cnt n U - (w.m n : ℝ) * (a + b * (n + 2)))) := hasSum_sum_of_ne_finset_zero fun n hn => by
    have h5 : (cnt n U : ℝ) = a + b * (n + 2) := by exact_mod_cast h n (by simpa using hn)
    rw [h5, sub_self]
  refine ⟨w.M₀ * a + w.M₁ * b + ∑ n ∈ Finset.range n₀, (w.m n * cnt n U - w.m n * (a + b * (n + 2))), ?_⟩
  have h6 := h1.add h4
  have h7 : (fun n => (w.m n : ℝ) * (a + b * (n + 2)) + ((w.m n : ℝ) * cnt n U - (w.m n : ℝ) * (a + b * (n + 2)))) = fun n => (w.m n : ℝ) * cnt n U :=
    funext fun n => by ring
  rw [h7] at h6
  convert h6 using 1
  push_cast
  rfl

open Classical in
/-- **The measure `ν_D` of Lemma 6.** Each point of the cycle `n` has the mass `m n`, and the other points have the mass zero. -/
noncomputable def ν : Charge D ℚ where
  toFun U := if h : ∃ q : ℚ, HasSum (fun n => (w.m n : ℝ) * cnt n U) q then h.choose else 0
  union' U V hU hV hd := by
    have h1 := w.exists_hasSum hU
    have h2 := w.exists_hasSum hV
    have h3 := w.exists_hasSum (hU.union hV)
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
    have h4 := h1.choose_spec.add h2.choose_spec
    have h5 : (fun n => (w.m n : ℝ) * cnt n U + (w.m n : ℝ) * cnt n V) = fun n => (w.m n : ℝ) * cnt n (U ∪ V) := funext fun n => by
      rw [cnt_union n hd]; push_cast; ring
    rw [h5] at h4
    exact_mod_cast h3.choose_spec.unique h4

theorem hasSum_ν {U : Set D} (hU : IsClopen U) : HasSum (fun n => (w.m n : ℝ) * cnt n U) (w.ν U) := by
  classical
  have h1 := w.exists_hasSum hU
  have h2 : w.ν U = h1.choose := dite_eq_left h1
  rw [h2]; exact h1.choose_spec

/-- The value of the measure is determined by the sum. -/
theorem ν_eq {U : Set D} (hU : IsClopen U) {q : ℚ} (h : HasSum (fun n => (w.m n : ℝ) * cnt n U) q) : w.ν U = q := by
  exact_mod_cast (w.hasSum_ν hU).unique h

/-- **Lemma 6, part 2.** The measure is invariant. -/
theorem ν_shift (k : ℤ) {U : Set D} (hU : IsClopen U) : w.ν (shift k ⁻¹' U) = w.ν U := by
  refine w.ν_eq (hU.preimage (shift k).continuous) ?_
  simp only [cnt_shift]
  exact w.hasSum_ν hU

theorem cnt_univ (n : ℕ) : cnt n univ = 2 * (n + 2) := by
  have h : {j : ZMod (2 * (n + 2)) | cyc n j ∈ univ} = univ := eq_univ_of_forall fun _ => trivial
  rw [cnt, h, ncard_univ, Nat.card_zmod]

theorem cnt_A_zero (n : ℕ) : cnt n (A 0) = 1 := by
  have h : {j : ZMod (2 * (n + 2)) | cyc n j ∈ A 0} = {0} := by
    ext j
    rw [mem_ofPred_eq, mem_A_zero, mem_singleton_iff]
    constructor
    · rintro (h | ⟨m, h⟩)
      · exact D.noConfusion h
      · obtain ⟨rfl, h2⟩ := D.cyc.inj h
        exact eq_of_heq h2
    · rintro rfl; exact Or.inr ⟨n, rfl⟩
  rw [cnt, h, ncard_singleton]

theorem cnt_A_one (n : ℕ) : cnt n (A 1) = 1 := by
  have h : {j : ZMod (2 * (n + 2)) | cyc n j ∈ A 1} = {((n + 2 : ℕ) : ZMod (2 * (n + 2)))} := by
    ext j
    rw [mem_ofPred_eq, mem_A_one, mem_singleton_iff]
    constructor
    · rintro (h | ⟨m, h⟩)
      · exact D.noConfusion h
      · obtain ⟨rfl, h2⟩ := D.cyc.inj h
        exact eq_of_heq h2
    · rintro rfl; exact Or.inr ⟨n, rfl⟩
  rw [cnt, h, ncard_singleton]

theorem A_disjoint {e e' : Fin 3} (h : e ≠ e') : Disjoint (A e) (A e') := disjoint_left.2 fun _ hu hu' => h (Eq.trans (Eq.symm hu) hu')

theorem A_union : A 0 ∪ A 1 ∪ A 2 = univ := eq_univ_of_forall fun u => by
  have h : kind u = 0 ∨ kind u = 1 ∨ kind u = 2 := by generalize kind u = x; fin_cases x <;> simp
  rcases h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem cnt_A_two (n : ℕ) : cnt n (A 2) + 2 = 2 * (n + 2) := by
  have h1 := cnt_union n (disjoint_union_left.2 ⟨A_disjoint (show (0 : Fin 3) ≠ 2 by decide), A_disjoint (show (1 : Fin 3) ≠ 2 by decide)⟩)
  rw [A_union, cnt_union n (A_disjoint (by decide)), cnt_univ, cnt_A_zero, cnt_A_one] at h1
  omega

/-- **Lemma 6, part 2.** The masses of `A₀`, `A₁` and `A₂`. -/
theorem ν_A_zero : w.ν (A 0) = w.M₀ := w.ν_eq (isClopen_A 0) (by simpa [cnt_A_zero] using w.hasSum_zero)
theorem ν_A_one : w.ν (A 1) = w.M₀ := w.ν_eq (isClopen_A 1) (by simpa [cnt_A_one] using w.hasSum_zero)
theorem ν_A_two : w.ν (A 2) = 2 * w.M₁ - 2 * w.M₀ := w.ν_eq (isClopen_A 2) (by
  have h1 := (w.hasSum_one.mul_left (2 : ℝ)).sub (w.hasSum_zero.mul_left (2 : ℝ))
  have h2 : (fun n => (w.m n : ℝ) * cnt n (A 2)) = fun n => 2 * ((w.m n : ℝ) * (n + 2)) - 2 * w.m n := funext fun n => by
    have h3 : (cnt n (A 2) : ℝ) = 2 * (n + 2) - 2 := by
      have h4 : ((cnt n (A 2) + 2 : ℕ) : ℝ) = ((2 * (n + 2) : ℕ) : ℝ) := by rw [cnt_A_two]
      push_cast at h4
      linarith
    rw [h3]; ring
  rw [h2]
  push_cast
  exact h1)

/-- The mass of `A₂` as a series, as in the text. -/
theorem hasSum_A_two : HasSum (fun n : ℕ => (2 * ((n : ℝ) + 2) - 2) * w.m n) (w.ν (A 2)) := by
  have h1 := w.hasSum_ν (isClopen_A 2)
  have h2 : (fun n => (w.m n : ℝ) * cnt n (A 2)) = fun n : ℕ => (2 * ((n : ℝ) + 2) - 2) * w.m n := funext fun n => by
    have h3 : (cnt n (A 2) : ℝ) = 2 * (n + 2) - 2 := by
      have h4 : ((cnt n (A 2) + 2 : ℕ) : ℝ) = ((2 * (n + 2) : ℕ) : ℝ) := by rw [cnt_A_two]
      push_cast at h4
      linarith
    rw [h3]; ring
  rwa [h2] at h1

theorem ν_cyc (n : ℕ) (j : ZMod (2 * (n + 2))) : w.ν {cyc n j} = w.m n := by
  have h1 : ∀ n', cnt n' {cyc n j} = if n' = n then 1 else 0 := fun n' => by
    by_cases h : n' = n
    · subst h
      have h2 : {i : ZMod (2 * (n' + 2)) | cyc n' i ∈ ({cyc n' j} : Set D)} = {j} := by
        ext i
        rw [mem_ofPred_eq, mem_singleton_iff, mem_singleton_iff]
        exact ⟨fun h => eq_of_heq (D.cyc.inj h).2, fun h => by rw [h]⟩
      rw [cnt, h2, ncard_singleton, ite_eq_left rfl]
    · have h2 : {i : ZMod (2 * (n' + 2)) | cyc n' i ∈ ({cyc n j} : Set D)} = ∅ := eq_empty_of_forall_notMem fun i hi => h (D.cyc.inj hi).1
      rw [cnt, h2, ncard_empty, ite_eq_right h]
  refine w.ν_eq ⟨isClosed_singleton, isOpen_cyc n j⟩ ?_
  have h2 := hasSum_single (f := fun n' => (w.m n' : ℝ) * cnt n' {cyc n j}) n fun n' hn' => by rw [h1, ite_eq_right hn']; simp
  simpa [h1] using h2

/-- **Lemma 6, part 2.** Nonempty clopen sets have positive mass. -/
theorem posOn_ν : PosOn w.ν univ := fun U _ hU hne => by
  obtain ⟨n, j, h⟩ := exists_cyc_mem hU.2 hne
  have h1 : 0 < cnt n U := (ncard_pos (toFinite _)).2 ⟨j, h⟩
  have h2 := w.hasSum_ν hU
  have h3 : (0 : ℝ) < w.ν U := by
    refine lt_of_lt_of_le ?_ (le_hasSum h2 n fun n' _ => ?_)
    · exact mul_pos (by exact_mod_cast w.pos n) (by exact_mod_cast h1)
    · exact mul_nonneg (by exact_mod_cast (w.pos n').le) (Nat.cast_nonneg _)
  exact_mod_cast h3

end Weights

end Paper11
