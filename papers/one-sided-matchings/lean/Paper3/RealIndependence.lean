import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Cardinality
import Paper3.IntervalAlgebra

/-!
# Paper 3, Appendix B.2: Countable `ℚ`-linear independence in `ℝ` and rotation covers

Constructs a `ℚ`-linearly independent sequence `qIndepSeq : ℕ → ℝ` with `qIndepSeq 0 = 1`,
proves `dense_int_combo` (`ℤ α + ℤ β` is dense in `ℝ` when `α, β` are `ℚ`-independent),
and proves `exists_rot_cover_Ico` (constructive finite rotation cover of `[0, 1)` by shifts of
any nondegenerate interval `[a, b)`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace MinimalCenter

/-! #### Step 1: Countable `ℚ`-linearly independent family in `ℝ` starting with `1` -/

private theorem countable_qSpan_fin {n : ℕ} (f : Fin n → ℝ) :
    (Submodule.span ℚ (Set.range f) : Set ℝ).Countable := by
  let M : Submodule ℚ ℝ :=
    { carrier := Set.range (fun c : Fin n → ℚ => ∑ k : Fin n, (c k : ℝ) * f k)
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, ?_⟩
        simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro q _ ⟨c, rfl⟩
        refine ⟨fun k => q * c k, ?_⟩
        simp only [Rat.smul_def, Finset.mul_sum, Rat.cast_mul, mul_assoc] }
  have hsub : Submodule.span ℚ (Set.range f) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨fun j => if j = k then 1 else 0, ?_⟩
    simp [apply_ite (Rat.cast : ℚ → ℝ)]
  exact (Set.countable_range _).mono hsub

private theorem exists_notMem_qSpan_fin {n : ℕ} (f : Fin n → ℝ) :
    ((Submodule.span ℚ (Set.range f) : Set ℝ)ᶜ).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  have huniv : (Set.univ : Set ℝ).Countable := h ▸ countable_qSpan_fin f
  exact not_countable (Set.countable_univ_iff.mp huniv)

/-- Recursively choose a sequence `qIndepSeq : ℕ → ℝ` with `qIndepSeq 0 = 1` such that
`qIndepSeq (n + 1)` lies outside the countable `ℚ`-span of `{qIndepSeq 0, ..., qIndepSeq n}`. -/
noncomputable def qIndepSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => Classical.choose (exists_notMem_qSpan_fin (fun k : Fin (n + 1) => qIndepSeq k.1))

theorem qIndepSeq_zero : qIndepSeq 0 = 1 := by
  rw [qIndepSeq]

theorem qIndepSeq_notMem_span (n : ℕ) :
    qIndepSeq (n + 1) ∉ Submodule.span ℚ (Set.range (fun k : Fin (n + 1) => qIndepSeq k.1)) := by
  rw [qIndepSeq]
  exact Classical.choose_spec (exists_notMem_qSpan_fin (fun k : Fin (n + 1) => qIndepSeq k.1))

theorem linearIndependent_qIndepSeq : LinearIndependent ℚ qIndepSeq := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  let t : Finset ℕ := s.filter fun j => g j ≠ 0
  have htne : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  set m : ℕ := t.max' htne
  have hm_mem : m ∈ t := Finset.max'_mem t htne
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hsum_t : ∑ j ∈ t, g j • qIndepSeq j = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjs hjt => ?_
    have hj0 : g j = 0 := by
      by_contra hne; exact hjt (Finset.mem_filter.mpr ⟨hjs, hne⟩)
    simp [hj0]
  cases hm : m with
  | zero =>
    rw [hm] at hm_mem hgm
    have ht0 : t = {0} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun hj => Nat.eq_zero_of_le_zero (hm ▸ Finset.le_max' t j hj), fun h => h ▸ hm_mem⟩
    rw [ht0, Finset.sum_singleton, qIndepSeq_zero, Rat.smul_def, mul_one] at hsum_t
    exact hgm (Rat.cast_eq_zero.mp hsum_t)
  | succ k =>
    rw [hm] at hm_mem hgm
    have hsplit := Finset.add_sum_erase t (fun j => g j • qIndepSeq j) hm_mem
    rw [hsum_t] at hsplit
    have hmem : qIndepSeq (k + 1) ∈ Submodule.span ℚ (Set.range (fun j : Fin (k + 1) => qIndepSeq j.1)) := by
      have heq : qIndepSeq (k + 1) =
          ∑ j ∈ t.erase (k + 1), (-(g (k + 1))⁻¹ * g j) • qIndepSeq j := by
        have h1 : g (k + 1) • qIndepSeq (k + 1) = -(∑ j ∈ t.erase (k + 1), g j • qIndepSeq j) :=
          eq_neg_of_add_eq_zero_left hsplit
        calc qIndepSeq (k + 1)
            = (g (k + 1))⁻¹ • (g (k + 1) • qIndepSeq (k + 1)) := by
                rw [inv_smul_smul₀ hgm]
          _ = (g (k + 1))⁻¹ • (-(∑ j ∈ t.erase (k + 1), g j • qIndepSeq j)) := by rw [h1]
          _ = ∑ j ∈ t.erase (k + 1), (-(g (k + 1))⁻¹ * g j) • qIndepSeq j := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← neg_smul, ← mul_smul, neg_mul]
      rw [heq]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hjlt : j < k + 1 :=
        lt_of_le_of_ne (hm ▸ Finset.le_max' t j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
      exact ⟨⟨j, hjlt⟩, rfl⟩
    exact qIndepSeq_notMem_span k hmem

/-! #### Step 2: Dense additive subgroup `ℤα + ℤβ` via pigeonhole principle -/

/-- If `a, b : ℝ` are `ℚ`-linearly independent, then `ℤ • a + ℤ • b` is dense in `ℝ`. -/
theorem dense_int_combo {a b : ℝ}
    (hind : ∀ (p q : ℤ), (p : ℝ) * a + (q : ℝ) * b = 0 → p = 0 ∧ q = 0) :
    ∀ x : ℝ, ∀ ε > 0, ∃ p q : ℤ, |x - ((p : ℝ) * a + (q : ℝ) * b)| < ε := by
  have hb0 : b ≠ 0 := fun h => by
    have := hind 0 1 (by simp [h]); omega
  have hbpos : 0 < |b| := abs_pos.mpr hb0
  have hex_small : ∀ ε > 0, ∃ p q : ℤ, 0 < (p : ℝ) * a + (q : ℝ) * b ∧
      (p : ℝ) * a + (q : ℝ) * b < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (|b| / ε)
    have hNpos : 0 < N := by
      have : (0 : ℝ) < |b| / ε := div_pos hbpos hε
      exact_mod_cast this.trans hN
    let f : Fin (N + 1) → ℝ := fun k => (k.1 : ℝ) * a - (⌊(k.1 : ℝ) * a / |b|⌋ : ℝ) * |b|
    have hf_range : ∀ k : Fin (N + 1), 0 ≤ f k ∧ f k < |b| := fun k => by
      have h1 := Int.floor_le ((k.1 : ℝ) * a / |b|)
      have h2 := Int.lt_floor_add_one ((k.1 : ℝ) * a / |b|)
      have hm1 : (⌊(k.1 : ℝ) * a / |b|⌋ : ℝ) * |b| ≤ (k.1 : ℝ) * a := by
        have := mul_le_mul_of_nonneg_right h1 hbpos.le
        rwa [div_mul_cancel₀ _ hbpos.ne'] at this
      have hm2 : (k.1 : ℝ) * a < ((⌊(k.1 : ℝ) * a / |b|⌋ : ℝ) + 1) * |b| := by
        have := mul_lt_mul_of_pos_right h2 hbpos
        rwa [div_mul_cancel₀ _ hbpos.ne'] at this
      exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
    let bucket : Fin (N + 1) → Fin N := fun k =>
      ⟨Int.toNat ⌊f k * (N : ℝ) / |b|⌋, by
        have hlt : f k * (N : ℝ) / |b| < (N : ℝ) := by
          rw [div_lt_iff₀ hbpos]
          exact (mul_lt_mul_of_pos_right (hf_range k).2 (Nat.cast_pos.mpr hNpos)).trans_eq (mul_comm _ _)
        have hnn : 0 ≤ f k * (N : ℝ) / |b| :=
          div_nonneg (mul_nonneg (hf_range k).1 (Nat.cast_nonneg N)) hbpos.le
        have hfl_nn : 0 ≤ ⌊f k * (N : ℝ) / |b|⌋ := Int.floor_nonneg.mpr hnn
        have hfl_lt : (⌊f k * (N : ℝ) / |b|⌋ : ℝ) < (N : ℝ) :=
          (Int.floor_le _).trans_lt hlt
        have hfl_ltZ : ⌊f k * (N : ℝ) / |b|⌋ < (N : ℤ) := by exact_mod_cast hfl_lt
        omega⟩
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
    obtain ⟨k₁, k₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
    have hdiff_lt : |f k₁ - f k₂| < ε := by
      have hb_eq : ⌊f k₁ * (N : ℝ) / |b|⌋ = ⌊f k₂ * (N : ℝ) / |b|⌋ := by
        have h1 : 0 ≤ ⌊f k₁ * (N : ℝ) / |b|⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (mul_nonneg (hf_range k₁).1 (Nat.cast_nonneg N)) hbpos.le)
        have h2 : 0 ≤ ⌊f k₂ * (N : ℝ) / |b|⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (mul_nonneg (hf_range k₂).1 (Nat.cast_nonneg N)) hbpos.le)
        have hval := congrArg Fin.val hbeq
        dsimp only [bucket] at hval
        omega
      have hlt1 : |(f k₁ * (N : ℝ) / |b|) - (f k₂ * (N : ℝ) / |b|)| < 1 := by
        have h1a := Int.floor_le (f k₁ * (N : ℝ) / |b|)
        have h1b := Int.lt_floor_add_one (f k₁ * (N : ℝ) / |b|)
        have h2a := Int.floor_le (f k₂ * (N : ℝ) / |b|)
        have h2b := Int.lt_floor_add_one (f k₂ * (N : ℝ) / |b|)
        rw [hb_eq] at h1a h1b
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hfac : |f k₁ - f k₂| * ((N : ℝ) / |b|) < 1 := by
        have hEq : f k₁ * (N : ℝ) / |b| - f k₂ * (N : ℝ) / |b| = (f k₁ - f k₂) * ((N : ℝ) / |b|) := by
          ring
        rw [hEq, abs_mul, abs_of_pos (div_pos (Nat.cast_pos.mpr hNpos) hbpos)] at hlt1
        exact hlt1
      have hNε : |b| / (N : ℝ) < ε := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
        have := (div_lt_iff₀ hε).mp hN
        linarith
      have h1 : |f k₁ - f k₂| < |b| / (N : ℝ) := by
        rw [lt_div_iff₀ (Nat.cast_pos.mpr hNpos)]
        have := mul_lt_mul_of_pos_right hfac hbpos
        rw [one_mul, mul_assoc, div_mul_cancel₀ _ hbpos.ne'] at this
        exact this
      exact h1.trans hNε
    let sgn : ℤ := if 0 ≤ b then 1 else -1
    have hsgn : |b| = (sgn : ℝ) * b := by
      simp only [sgn]; split_ifs with h
      · simp [abs_of_nonneg h]
      · push Not at h; simp [abs_of_neg h]
    let p1 : ℤ := (k₁.1 : ℤ) - (k₂.1 : ℤ)
    let q1 : ℤ := -(⌊(k₁.1 : ℝ) * a / |b|⌋ - ⌊(k₂.1 : ℝ) * a / |b|⌋) * sgn
    have hcombo : f k₁ - f k₂ = (p1 : ℝ) * a + (q1 : ℝ) * b := by
      simp only [f, p1, q1]; push_cast; rw [hsgn]; ring
    have hnz : f k₁ - f k₂ ≠ 0 := by
      intro h0
      rw [hcombo] at h0
      have hp0 := (hind p1 q1 h0).1
      exact hne (Fin.ext (by dsimp [p1] at hp0; omega))
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · refine ⟨-p1, -q1, ?_, ?_⟩
      · have : ((-p1 : ℤ) : ℝ) * a + ((-q1 : ℤ) : ℝ) * b = -(f k₁ - f k₂) := by
          rw [hcombo]; push_cast; ring
        linarith
      · have : ((-p1 : ℤ) : ℝ) * a + ((-q1 : ℤ) : ℝ) * b = |f k₁ - f k₂| := by
          rw [abs_of_neg hlt, hcombo]; push_cast; ring
        linarith
    · refine ⟨p1, q1, by linarith, ?_⟩
      have : (p1 : ℝ) * a + (q1 : ℝ) * b = |f k₁ - f k₂| := by
        rw [abs_of_pos hgt, hcombo]
      linarith
  intro x ε hε
  obtain ⟨p0, q0, hδpos, hδlt⟩ := hex_small ε hε
  let δ : ℝ := (p0 : ℝ) * a + (q0 : ℝ) * b
  let m : ℤ := ⌊x / δ⌋
  refine ⟨m * p0, m * q0, ?_⟩
  have h1 := Int.floor_le (x / δ)
  have h2 := Int.lt_floor_add_one (x / δ)
  have hm1 : (m : ℝ) * δ ≤ x := by
    have := mul_le_mul_of_nonneg_right h1 hδpos.le
    rwa [div_mul_cancel₀ _ hδpos.ne'] at this
  have hm2 : x < ((m : ℝ) + 1) * δ := by
    have := mul_lt_mul_of_pos_right h2 hδpos
    rwa [div_mul_cancel₀ _ hδpos.ne'] at this
  have hEq : ((m * p0 : ℤ) : ℝ) * a + ((m * q0 : ℤ) : ℝ) * b = (m : ℝ) * δ := by
    simp only [δ]; push_cast; ring
  rw [hEq, abs_lt]
  exact ⟨by linarith, by linarith⟩


/-! #### Step 4: Pure real-line rotation covering & separation helpers -/

theorem exists_rot_cover_Ico {α a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hind : ∀ p q : ℤ, (p : ℝ) * α + (q : ℝ) = 0 → p = 0 ∧ q = 0) :
    ∃ (k : ℤ) (M : ℕ), ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ∃ m : Fin (M + 1), rot (((m.1 : ℤ) * k : ℤ) * α) t ∈ Set.Ico a b := by
  let len : ℝ := b - a
  have hlen : 0 < len := sub_pos.mpr hab
  have hind' : ∀ p q : ℤ, (p : ℝ) * α + (q : ℝ) * 1 = 0 → p = 0 ∧ q = 0 := by
    intro p q h; rw [mul_one] at h; exact hind p q h
  obtain ⟨k, q, hkq⟩ := dense_int_combo hind' (len / 2) (len / 2) (by linarith)
  rw [mul_one, abs_lt] at hkq
  let δ : ℝ := (k : ℝ) * α + (q : ℝ)
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδlt : δ < len := by dsimp [δ]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  refine ⟨k, M, fun t ht => ?_⟩
  have hrot_eq : ∀ m : ℕ, rot (((m : ℤ) * k : ℤ) * α) t = Int.fract (t + (m : ℝ) * δ) := fun m => by
    simp only [rot]
    have h1 : t + (m : ℝ) * δ = (t + (((m : ℤ) * k : ℤ) : ℝ) * α) + ((m * q : ℤ) : ℝ) := by
      dsimp [δ]; push_cast; ring
    rw [h1, Int.fract_add_intCast]
  by_cases ht_in : a ≤ t ∧ t < b
  · refine ⟨⟨0, Nat.zero_lt_succ M⟩, ?_⟩
    rw [hrot_eq 0]; simp only [Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr ht]
    exact ht_in
  · let target : ℝ := if t < b then a else a + 1
    have htar_lo : target - t < 1 := by
      dsimp [target]; split_ifs with h
      · linarith [ht.1]
      · push Not at h; linarith [ht.2]
    have hpos_gap : 0 < target - t := by
      dsimp [target]; split_ifs with h
      · by_contra hle; push Not at hle; exact ht_in ⟨by linarith, h⟩
      · linarith [ht.2]
    let m : ℕ := Int.toNat ⌈(target - t) / δ⌉
    have hnn : 0 ≤ ⌈(target - t) / δ⌉ := Int.ceil_nonneg (div_nonneg hpos_gap.le hδ0.le)
    have hcast : (m : ℝ) = (⌈(target - t) / δ⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    have hm_ge : (target - t) / δ ≤ (m : ℝ) := hcast ▸ Int.le_ceil _
    have hm_lt : (m : ℝ) < (target - t) / δ + 1 := hcast ▸ Int.ceil_lt_add_one _
    have hm_leM : m < M + 1 := by
      have hlt' : (m : ℝ) < (M : ℝ) + 1 := by
        have : (target - t) / δ < (M : ℝ) := (div_lt_div_of_pos_right htar_lo hδ0).trans hM
        linarith
      exact_mod_cast hlt'
    refine ⟨⟨m, hm_leM⟩, ?_⟩
    rw [hrot_eq m]
    have hlo : target ≤ t + (m : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_right hm_ge hδ0.le
      rw [div_mul_cancel₀ _ hδ0.ne'] at this; linarith
    have hhi : t + (m : ℝ) * δ < target + len := by
      have := mul_lt_mul_of_pos_right hm_lt hδ0
      rw [add_mul, one_mul, div_mul_cancel₀ _ hδ0.ne'] at this; linarith
    dsimp [target] at hlo hhi
    split_ifs at hlo hhi with htb
    · have hfl : ⌊t + (m : ℝ) * δ⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; dsimp [len] at hhi; linarith⟩
      simp only [Int.fract, hfl, Int.cast_zero, sub_zero]
      exact ⟨hlo, by dsimp [len] at hhi; linarith⟩
    · have hfl : ⌊t + (m : ℝ) * δ⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; dsimp [len] at hhi; linarith⟩
      simp only [Int.fract, hfl, Int.cast_one]
      exact ⟨by linarith, by dsimp [len] at hhi; linarith⟩

end MinimalCenter
end Paper3
