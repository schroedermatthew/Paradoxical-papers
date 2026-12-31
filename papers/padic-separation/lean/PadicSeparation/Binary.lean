import PadicSeparation.Lower

/-! # §1. The sharp binary example -/

open Finset
noncomputable section
namespace PadicSeparation
variable {N : ℕ}

/-- For digits of absolute value at most one the first nonzero digit gives
the exact valuation. All later terms are divisible by one more power of two. -/
theorem binary_value (c : Coeff N) (bd : bounded 1 c) (j : Fin (N+1))
    (hj : c j ≠ 0) (first : ∀ i, i < j → c i = 0) :
    ν (value (2 : ℤ_[2]) c) = j.val := by
  let f (i : Fin (N+1)) := (c i : ℤ_[2]) * 2 ^ i.val
  have rest : (2 : ℤ_[2]) ^ (j.val+1) ∣ ∑ i ∈ univ.erase j, f i := by
    apply Finset.dvd_sum
    intro i hi
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h|h
    · simp [f,first i h]
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  have split : value (2 : ℤ_[2]) c = (∑ i ∈ univ.erase j, f i) + f j :=
    (sum_erase_add _ _ (mem_univ j)).symm
  apply le_antisymm
  · by_contra! h
    have e := (ENat.add_one_le_iff (by simp : (j.val : ℕ∞) ≠ ⊤)).mpr h
    rw [← Nat.cast_succ,le_ν,split] at e
    have d := dvd_sub e rest
    rw [add_sub_cancel_left] at d
    norm_num at d
    have ht := bd j
    have hc : c j = 1 ∨ c j = -1 := by omega
    have bad : (2 : ℤ_[2])^(j.val+1) ∣ (2 : ℤ_[2])^j.val := by
      rcases hc with h|h <;> simpa [f,h] using d
    have n : ¬ (2 : ℤ)^(j.val+1) ∣ (2 : ℤ)^j.val :=
      fun e => (pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) (Nat.lt_succ_self j.val)).not_ge
        (Int.le_of_dvd (by positivity) e)
    exact n ((PadicInt.pow_p_dvd_int_iff (p := 2) _ _).mp (by simpa using bad))
  · rw [le_ν,split]
    simp only [Nat.cast_ofNat]
    exact dvd_add ((pow_dvd_pow _ (Nat.le_succ _)).trans rest) (dvd_mul_left _ _)

theorem binary_example (N : ℕ) : V 0 N (2 : ℤ_[2]) = N := by
  have h : V 0 N (2 : ℤ_[2]) = maxVal N 1 (2 : ℤ_[2]) := by simp [V]
  rw [h]
  apply le_antisymm
  · apply maxVal_le
    intro c ne bd
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    let S := univ.filter (fun j => c j ≠ 0)
    have sn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let j := S.min' sn
    have hj := (mem_filter.mp (S.min'_mem sn)).2
    have first (k) (hk : k < j) : c k = 0 := by
      by_contra e
      exact hk.not_ge (S.min'_le k (mem_filter.mpr ⟨mem_univ _,e⟩))
    rw [binary_value c bd j hj first]
    exact ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ j.prop)
  · let c : Coeff N := fun i => if i = Fin.last N then 1 else 0
    have ne : c (Fin.last N) ≠ 0 := by simp [c]
    have bd : bounded 1 c := by intro i; unfold c; split <;> norm_num
    have a := le_maxVal (fun e => ne (congrFun e _)) bd (2 : ℤ_[2])
    rw [binary_value c bd _ ne (fun i hi => ite_eq_right hi.ne)] at a
    exact a
end PadicSeparation
