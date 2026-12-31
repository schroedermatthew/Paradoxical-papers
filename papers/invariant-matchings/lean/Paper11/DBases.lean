import Paper11.DSpace

/-!
# Paper 11: the topology of the space of cycles (Section 5)

The text defines the topology of `D` by neighborhood bases. This file shows that the topology of `DSpace` has these bases. The index `N` of the text
runs over the numbers `n + 2`.
-/

namespace Paper11

open Set Function Filter Topology

namespace D

/-- The point of the long cycle `n` that corresponds to the position `k` of the line `e`. -/
def near (e : Bool) (k : ℤ) (n : ℕ) : D := cyc n ((if e then ((n + 2 : ℕ) : ZMod (2 * (n + 2))) else 0) + k)

theorem code_near {e : Bool} {n : ℕ} {i k : ℤ} (h : |i + k| < n + 2) : code (near e i n) k = code (line e i) k := by
  cases e
  · simp only [near, Bool.false_eq_true, ite_false, zero_add]; exact code_first h
  · simp only [near, ite_true]; exact code_second h

theorem tendsto_near (e : Bool) (k : ℤ) : Tendsto (near e k) atTop (𝓝 (line e k)) := tendsto_iff.2 fun l => by
  filter_upwards [eventually_ge_atTop (|k + l|).toNat] with n hn
  refine code_near ?_
  have := Int.self_le_toNat |k + l|
  omega

/-- The basic neighborhood `U_N(γ_e, k)` of the text. -/
def tail (e : Bool) (k : ℤ) (N : ℕ) : Set D := insert (line e k) {u | ∃ n : ℕ, N ≤ n + 2 ∧ u = near e k n}

/-- The basic neighborhood `U_m(∞)` of the text. -/
def far (m : ℕ) : Set D := {u | (∀ n : ℕ, n + 2 < 3 * m → ∀ j, u ≠ cyc n j) ∧ ∀ (e : Bool) (k : ℤ), |k| ≤ m → u ∉ tail e k (3 * m)}

/-- A set that contains the limit and almost all members of the sequence is open. -/
theorem isOpen_tail (e : Bool) (k : ℤ) (N : ℕ) : IsOpen (tail e k N) := by
  rw [isOpen_iff_mem_nhds]
  rintro u (rfl | ⟨n, hn, rfl⟩)
  swap
  · exact mem_of_superset ((isOpen_cyc _ _).mem_nhds rfl) (singleton_subset_iff.2 (Or.inr ⟨n, hn, rfl⟩))
  -- the marked set through the point, without the finitely many points of short cycles
  let a : Fin 3 := if e then 1 else 0
  have h1 : IsOpen (shift (-k) ⁻¹' A a \ (fun n => near e k n) '' {n | n + 2 < N}) := by
    refine IsOpen.sdiff ((isClopen_A a).2.preimage (shift (-k)).continuous) ?_
    exact (((Set.finite_lt_nat N).subset fun n hn => by have : n + 2 < N := hn; change n < N; omega).image _).isClosed
  have h2 : line e k ∈ shift (-k) ⁻¹' A a \ (fun n => near e k n) '' {n | n + 2 < N} := by
    refine ⟨?_, ?_⟩
    · change kind (line e (k + -k)) = a
      rw [add_neg_cancel]
      cases e <;> rfl
    · rintro ⟨n, -, h⟩
      exact D.noConfusion h
  refine mem_of_superset (h1.mem_nhds h2) ?_
  rintro u ⟨hu, hu'⟩
  have h3 : u = line e k ∨ ∃ n, u = near e k n := by
    have h4 : adv (-k) u ∈ A a := hu
    have h5 : u = adv k (adv (-k) u) := by rw [adv_adv, neg_add_cancel, adv_zero]
    cases e
    · rcases mem_A_zero.1 h4 with h | ⟨n, h⟩
      · left; rw [h5, h]; simp [adv]
      · right; exact ⟨n, by rw [h5, h]; simp [adv, near]⟩
    · rcases mem_A_one.1 h4 with h | ⟨n, h⟩
      · left; rw [h5, h]; simp [adv]
      · right; exact ⟨n, by rw [h5, h]; simp [adv, near]⟩
  rcases h3 with rfl | ⟨n, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨n, ?_, rfl⟩
    by_contra h
    exact hu' ⟨n, not_le.1 h, rfl⟩

/-- **The neighborhood base of the points of the lines.** -/
theorem hasBasis_line (e : Bool) (k : ℤ) : (𝓝 (line e k)).HasBasis (fun N : ℕ => 2 * |k| + 2 < N) (tail e k) := by
  refine ⟨fun U => ⟨fun hU => ?_, fun ⟨N, _, hN⟩ => mem_of_superset ((isOpen_tail e k N).mem_nhds (Or.inl rfl)) hN⟩⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_near e k).eventually hU)
  refine ⟨max (n₀ + 2) ((2 * |k| + 3).toNat), ?_, ?_⟩
  · have := Int.self_le_toNat (2 * |k| + 3)
    push_cast
    exact lt_of_lt_of_le (by omega) (le_max_right _ _)
  · rintro u (rfl | ⟨n, hn, rfl⟩)
    · exact mem_of_mem_nhds hU
    · exact hn₀ n (by have := (le_max_left _ _).trans hn; omega)

theorem isClosed_tail (e : Bool) (k : ℤ) (N : ℕ) : IsClosed (tail e k N) := by
  have h : IsCompact (tail e k N) := by
    refine isCompact_of_finite_subcover fun {ι} U hU hcov => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (Or.inl rfl))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_near e k).eventually ((hU i).mem_nhds hi))
    have h0 : {n : ℕ | n < n₀ ∧ N ≤ n + 2}.Finite := (Set.finite_lt_nat n₀).subset fun n hn => hn.1
    have h1 := h0.image fun n => near e k n
    obtain ⟨t, ht⟩ := h1.isCompact.elim_finite_subcover U hU fun u ⟨n, hn, h⟩ => hcov (Or.inr ⟨n, hn.2, h.symm⟩)
    classical
    refine ⟨insert i t, ?_⟩
    rintro u (rfl | ⟨n, hn, rfl⟩)
    · exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i t, hi⟩
    · by_cases h2 : n < n₀
      · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 (ht ⟨n, ⟨h2, hn⟩, rfl⟩)
        exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem hj, hj'⟩
      · exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i t, hn₀ n (not_lt.1 h2)⟩
  exact h.isClosed

theorem isOpen_far (m : ℕ) : IsOpen (far m) := by
  have h1 : far m = (⋂ n ∈ {n : ℕ | n + 2 < 3 * m}, (range (cyc n))ᶜ) ∩ ⋂ e : Bool, ⋂ k ∈ {k : ℤ | |k| ≤ m}, (tail e k (3 * m))ᶜ := by
    ext u
    simp only [far, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_range, not_exists]
    exact ⟨fun h => ⟨fun n hn j => Ne.symm (h.1 n hn j), fun e k hk => h.2 e k hk⟩, fun h => ⟨fun n hn j => Ne.symm (h.1 n hn j), h.2⟩⟩
  rw [h1]
  refine IsOpen.inter (((Set.finite_lt_nat (3 * m)).subset fun n hn => by have : n + 2 < 3 * m := hn; change n < 3 * m; omega).isOpen_biInter
    fun n _ => (finite_range _).isClosed.isOpen_compl) (isOpen_iInter_of_finite fun e => ?_)
  exact ((Set.finite_Icc (-(m : ℤ)) m).subset fun k hk => abs_le.1 hk).isOpen_biInter fun k _ => (isClosed_tail e k _).isOpen_compl

/-- **The neighborhood base of the point at infinity.** -/
theorem hasBasis_inf : (𝓝 inf).HasBasis (fun m : ℕ => 2 ≤ m) far := by
  have hinf : ∀ m, inf ∈ far m := fun m => ⟨fun n _ j h => D.noConfusion h, fun e k _ h => by
    rcases h with h | ⟨n, -, h⟩
    · exact D.noConfusion h
    · exact D.noConfusion h⟩
  refine ⟨fun U => ⟨fun hU => ?_, fun ⟨m, _, hm⟩ => mem_of_superset ((isOpen_far m).mem_nhds (hinf m)) hm⟩⟩
  -- a neighborhood contains all points without marks in a finite window
  have h1 : ∃ m : ℕ, ∀ u, (∀ k : ℤ, |k| ≤ m → code u k = 2) → u ∈ U := by
    by_contra hcon
    push Not at hcon
    choose v hv hv' using hcon
    have h2 : Tendsto v atTop (𝓝 inf) := tendsto_iff.2 fun k => by
      filter_upwards [eventually_ge_atTop k.natAbs] with n hn
      exact hv n k (by rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
    obtain ⟨n, hn⟩ := (h2.eventually hU).exists
    exact hv' n hn
  obtain ⟨m, hm⟩ := h1
  refine ⟨m + 2, by omega, fun u hu => hm u fun k hk => ?_⟩
  -- a mark in the window puts the point into one of the removed sets
  have hk' : |-k| ≤ ((m + 2 : ℕ) : ℤ) := by rw [abs_neg]; push_cast; omega
  have h2 : kind (adv k u) ≠ 0 := fun h => by
    have h5 : u = adv (-k) (adv k u) := by rw [adv_adv, add_neg_cancel, adv_zero]
    rcases mem_A_zero.1 (show adv k u ∈ A 0 from h) with h3 | ⟨n, h3⟩
    · exact hu.2 false (-k) hk' (Or.inl (by rw [h5, h3]; simp [adv]))
    · have h6 : u = near false (-k) n := by rw [h5, h3]; simp [adv, near]
      by_cases h7 : n + 2 < 3 * (m + 2)
      · exact hu.1 n h7 _ h6
      · exact hu.2 false (-k) hk' (Or.inr ⟨n, not_lt.1 h7, h6⟩)
  have h3 : kind (adv k u) ≠ 1 := fun h => by
    have h5 : u = adv (-k) (adv k u) := by rw [adv_adv, add_neg_cancel, adv_zero]
    rcases mem_A_one.1 (show adv k u ∈ A 1 from h) with h3 | ⟨n, h3⟩
    · exact hu.2 true (-k) hk' (Or.inl (by rw [h5, h3]; simp [adv]))
    · have h6 : u = near true (-k) n := by rw [h5, h3]; simp [adv, near]
      by_cases h7 : n + 2 < 3 * (m + 2)
      · exact hu.1 n h7 _ h6
      · exact hu.2 true (-k) hk' (Or.inr ⟨n, not_lt.1 h7, h6⟩)
  change kind (adv k u) = 2
  generalize kind (adv k u) = x at h2 h3 ⊢
  fin_cases x <;> simp_all

end D

end Paper11
