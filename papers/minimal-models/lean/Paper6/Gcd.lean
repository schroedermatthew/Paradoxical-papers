import Paper5.Period

/-! # The gcd of a set of rows (§1.2)
The order zero stands for infinity, as in Paper 5. -/

namespace Paper6
open Set
abbrev Rows := Set ℕ+

def rowSpan (J : Rows) : AddSubgroup ℤ :=
  AddSubgroup.closure ((fun k : ℕ+ => (k.val : ℤ)) '' J)

noncomputable def rowGcd (J : Rows) : ℕ :=
  addOrderOf (QuotientAddGroup.mk (1 : ℤ) : ℤ ⧸ rowSpan J)

theorem mem_rowSpan {z : ℤ} {J : Rows} : z ∈ rowSpan J ↔ (rowGcd J : ℤ) ∣ z := by
  rw [rowGcd, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff, zsmul_eq_mul, mul_one, Int.cast_id]

theorem rowGcd_dvd {k : ℕ+} {J : Rows} (hk : k ∈ J) : rowGcd J ∣ k.val := by
  rw [← Int.natCast_dvd_natCast, ← mem_rowSpan]
  exact AddSubgroup.subset_closure (Set.mem_image_of_mem _ hk)

theorem dvd_rowGcd {d : ℕ} {J : Rows} : d ∣ rowGcd J ↔ ∀ k ∈ J, d ∣ k.val := by
  constructor
  · exact fun h k hk => h.trans (rowGcd_dvd hk)
  · intro h
    have aux : ∀ z ∈ rowSpan J, (d : ℤ) ∣ z := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨k, hk, rfl⟩ := hz
        exact Int.natCast_dvd_natCast.mpr (h k hk)
      | zero => exact dvd_zero _
      | add _ _ _ _ a b => exact dvd_add a b
      | neg _ _ a => exact dvd_neg.mpr a
    exact Int.natCast_dvd_natCast.mp (aux _ (mem_rowSpan.mpr dvd_rfl))

theorem rowGcd_mono {I J : Rows} (h : I ⊆ J) : rowGcd J ∣ rowGcd I :=
  dvd_rowGcd.mpr fun _ hk => rowGcd_dvd (h hk)

@[simp] theorem rowGcd_empty : rowGcd ∅ = 0 :=
  zero_dvd_iff.mp (dvd_rowGcd.mpr (by simp))

@[simp] theorem rowGcd_singleton (k : ℕ+) : rowGcd {k} = k.val :=
  Nat.dvd_antisymm (rowGcd_dvd (mem_singleton k)) (dvd_rowGcd.mpr (by simp))

theorem rowGcd_pos {J : Rows} (h : J.Nonempty) : 0 < rowGcd J := by
  obtain ⟨k, hk⟩ := h
  exact Nat.pos_of_dvd_of_pos (rowGcd_dvd hk) k.property

/-- §1.2. The gcd of any set of rows is attained on a finite subset. -/
theorem finite_gcd (J : Rows) : ∃ F : Finset ℕ+, ↑F ⊆ J ∧ rowGcd F = rowGcd J := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · exact ⟨∅, by simp⟩
  have ex : ∃ n : ℕ, ∃ F : Finset ℕ+, ↑F ⊆ J ∧ j ∈ F ∧ rowGcd F = n :=
    ⟨_, {j}, by simpa, by simp, rfl⟩
  obtain ⟨F, hF, hjF, e⟩ := Nat.find_spec ex
  refine ⟨F, hF, Nat.dvd_antisymm (dvd_rowGcd.mpr ?_) (rowGcd_mono hF)⟩
  intro k hk
  have sub : (↑(insert k F) : Rows) ⊆ J := by
    rw [Finset.coe_insert]
    exact insert_subset hk hF
  have le : rowGcd F ≤ rowGcd (insert k F : Finset ℕ+) :=
    e.le.trans <| Nat.find_min' ex (m := rowGcd (insert k F : Finset ℕ+)) ⟨insert k F, sub, Finset.mem_insert_of_mem hjF, rfl⟩
  have ge : rowGcd (insert k F : Finset ℕ+) ≤ rowGcd F :=
    Nat.le_of_dvd (rowGcd_pos ⟨j, hjF⟩)
      (rowGcd_mono (by simp))
  rw [le_antisymm le ge]
  exact rowGcd_dvd (by simp)

def periodRows (n : ℕ) : Rows := {k | k.val = n}

/-- §1.3. The empty choice gives infinity, and single rows give every positive period. -/
@[simp] theorem periodRows_gcd (n : ℕ) : rowGcd (periodRows n) = n := by
  rcases n with _ | n
  · have h : periodRows 0 = ∅ := Set.eq_empty_of_forall_notMem fun k => k.property.ne'
    rw [h, rowGcd_empty]
  · have h : periodRows (n+1) = {(⟨n+1, Nat.succ_pos _⟩ : ℕ+)} := by
      ext k
      change (k : ℕ) = (↑(⟨n+1, Nat.succ_pos _⟩ : ℕ+) : ℕ) ↔ k = (⟨n+1, Nat.succ_pos _⟩ : ℕ+)
      exact PNat.coe_injective.eq_iff
    rw [h]
    exact rowGcd_singleton (⟨n+1, Nat.succ_pos _⟩ : ℕ+)
end Paper6
