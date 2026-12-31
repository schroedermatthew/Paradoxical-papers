import Paper6.FiniteRows

/-! # The finite stage test (§8)
The empty stage uses only a map from the base. For a nonempty set of rows
one may increase the stage past the largest index before applying (19). -/
namespace Paper6
open Filter Paper5
variable {Γ W B T : Type} [Group Γ]
  [TopologicalSpace W] [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
  [MulAction Γ W] [ContinuousConstSMul Γ W]
  [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
  [TopologicalSpace T] [MulAction Γ T] [ContinuousConstSMul Γ T]

theorem empty_stage (h : period Γ B = 0) (s : C(B,T))
    (e : ∀ (g : Γ) x, s (g • x) = g • s x) : period Γ T = 0 := by
  have d := period_dvd_of_map s e
  rwa [h, zero_dvd_iff] at d

/-- The integer form of (19) is equivalent to divisibility of the period. -/
theorem test_iff (Γ T : Type) [Group Γ] [TopologicalSpace T] [MulAction Γ T]
    [ContinuousConstSMul Γ T] (F : Finset ℕ+) :
    (∀ a : ℤ, a • (1 : C(T,ℤ)) ∈ differences Γ T → (rowGcd F : ℤ) ∣ a) ↔
      rowGcd F ∣ period Γ T := by
  simp_rw [← period_dvd_iff]
  exact ⟨fun h => Int.natCast_dvd_natCast.mp (h _ dvd_rfl),
    fun h _ d => (Int.natCast_dvd_natCast.mpr h).trans d⟩

/-- §8. Pull an equation back to the limit, then increase the stage. -/
theorem finite_test_of_stages {Z : SubMulAction Γ W} (S : ℕ → SubMulAction Γ W)
    (cl : ∀ n, IsClosed (S n : Set W)) (dec : ∀ n, (S (n+1) : Set W) ⊆ S n)
    (lim : (Z : Set W) = ⋂ n, (S n : Set W))
    (p : C(Z,T)) (eqv : ∀ (g : Γ) x, p (g • x) = g • p x)
    (F : Finset ℕ+) (infinite : F = ∅ → ∀ n, period Γ (S n) = 0)
    (test : F.Nonempty → ∀ n, (∀ k ∈ F, k.val ≤ n) →
      ∀ a : ℤ, a • (1 : C(S n,ℤ)) ∈ differences Γ (S n) → (rowGcd F : ℤ) ∣ a) :
    rowGcd F ∣ period Γ T := by
  have tail := StageLimit.eventually_period_dvd cl dec lim _ (period_dvd_of_map p eqv)
  obtain ⟨n,hn,hn'⟩ := (tail.and (eventually_ge_atTop (F.sup PNat.val))).exists
  refine dvd_trans ?_ hn
  rcases F.eq_empty_or_nonempty with e | ne
  · rw [infinite e n]
    exact dvd_zero _
  · exact (test_iff Γ (S n) F).mp (test ne n fun k hk => (Finset.le_sup hk).trans hn')

/-- A continuous test into the stage suffices even if no global continuous
completion of the rows exists. -/
theorem test_of_map {F : Finset ℕ+} (p : C(B,T))
    (eqv : ∀ (g : Γ) x, p (g • x) = g • p x)
    (ht : rowGcd F ∣ period Γ B) :
    ∀ a : ℤ, a • (1 : C(T,ℤ)) ∈ differences Γ T → (rowGcd F : ℤ) ∣ a :=
  (test_iff Γ T F).mpr (ht.trans (period_dvd_of_map p eqv))

end Paper6
