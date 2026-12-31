import Paper5.Basic

/-! # The subgroup of constant differences (§2.1) -/
namespace Paper5

variable (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]

theorem period_dvd_iff (z : ℤ) :
    (period Γ X : ℤ) ∣ z ↔ z • (1 : C(X, ℤ)) ∈ differences Γ X := by
  rw [period, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff]

theorem period_dvd_nat (n : ℕ) :
    period Γ X ∣ n ↔ n • (1 : C(X, ℤ)) ∈ differences Γ X := by
  rw [← Int.natCast_dvd_natCast, period_dvd_iff, natCast_zsmul]

theorem period_mem : period Γ X • (1 : C(X, ℤ)) ∈ differences Γ X :=
  (period_dvd_nat Γ X _).mp dvd_rfl

theorem period_least {n : ℕ} (hn : 0 < n) (h : n • (1 : C(X, ℤ)) ∈ differences Γ X) :
    0 < period Γ X ∧ period Γ X ≤ n :=
  let d := (period_dvd_nat Γ X _).mpr h
  ⟨Nat.pos_of_dvd_of_pos d hn, Nat.le_of_dvd hn d⟩

theorem period_zero_iff : period Γ X = 0 ↔
    ∀ z : ℤ, z • (1 : C(X, ℤ)) ∈ differences Γ X → z = 0 := by
  simp_rw [← period_dvd_iff]
  constructor
  · intro h
    simp [h]
  · intro h
    exact_mod_cast h _ dvd_rfl

variable {Γ X} {Y : Type*} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]

theorem differences_pullback (φ : C(Y, X)) (he : ∀ g : Γ, ∀ y, φ (g • y) = g • φ y)
    {f : C(X, ℤ)} (hf : f ∈ differences Γ X) : f.comp φ ∈ differences Γ Y := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨g, h, rfl⟩ := hf
    have eq : (h - pull g h).comp φ = h.comp φ - pull g (h.comp φ) := by
      ext y
      simp [he]
    rw [eq]
    exact sub_pull_mem _ _
  | zero => exact (differences Γ Y).zero_mem
  | add _ _ _ _ ih ik => exact (differences Γ Y).add_mem ih ik
  | neg _ _ ih => exact (differences Γ Y).neg_mem ih

theorem period_dvd_of_map (φ : C(Y, X)) (he : ∀ g : Γ, ∀ y, φ (g • y) = g • φ y) :
    period Γ Y ∣ period Γ X := by
  apply (period_dvd_nat Γ Y _).mpr
  have h := differences_pullback φ he (period_mem Γ X)
  simpa only [show (period Γ X • (1 : C(X, ℤ))).comp φ = period Γ X • (1 : C(Y, ℤ)) by
    ext y; simp] using h

end Paper5
