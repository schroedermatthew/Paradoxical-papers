import Paper7.RecurrentSinglesBase

/-! # Paper 7 §§6.5–7.4. Pair sums and intermediate bounds

The induction keeps a common constant n+3. The estimates for one
reserved incoming or outgoing pair also give the smaller constants
in §7.4. We keep the factor 4n on the side with the integer costs.
-/

noncomputable section
namespace Paper7
namespace Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

/-- Equation (7) preserves the unadjusted sum at either end. Twice the
minimum is below this sum, and twice the maximum is above it. -/
theorem pair_sum (i m : ℕ) (q : ℤ) :
    let p := G.pair i m q
    let s := G.β (m,false) q + G.β (m,true) q
    p.A false + p.A true = s ∧ p.B false + p.B true = s ∧
      2*p.w ≤ s ∧ s ≤ 2*p.v := by
  simp only [pair,Threshold.Pair.v,Threshold.Pair.w,A,B,u,Bool.false_eq_true,ite_false,ite_true]
  omega

end Recurrent.Game.Values

namespace Threshold.Levels
variable {n k R : ℕ} (L : Levels n) {t : ℤ}

/-- Equation (9) with the positive denominator cleared. -/
theorem scaled_slope (tests : L.SingleTests k R t) :
    4*(n:ℤ) * (n * (L.M t - L.M (t-1))) ≤
      (4*(n:ℤ)-1)*L.M (t-1) + 4*(n:ℤ)*cutoff k R t + k := by
  have h := L.test_bound tests.plain (by simp; omega)
  push_cast at h
  unfold W at h
  linarith only [h]

/-- Keep the actual number of unreserved arrivals, which is n or n−1. -/
theorem entry_estimate {a b : ℕ} {r : Finset (Palette n)} {z : ℤ}
    (hn : 0 < n) (prev : L.M (t-1) ≤ 0) (mono : L.M t ≤ L.M (t-1))
    (h : L.Test k R t a b r z) (room : a+b+r.card ≤ 2*n+1) :
    4*(n:ℤ)*(z-k+a*L.M t) ≤ L.W k (t-1) ∧ z ≤ ((a:ℤ)+2)*L.W k t := by
  have out := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b) prev
  have d : 1 ≤ 4*(n:ℤ) := by omega
  have bound := (mul_le_mul_of_nonneg_left
      (show z-k+a*L.M t ≤ (a:ℤ)*L.M t - b*L.M (t-1) + z - cutoff k R t by
        have := cutoff_le k R t
        omega) (show 0 ≤ 4*(n:ℤ) by omega)).trans (L.test_bound h room)
  have hw : (k:ℤ) ≤ L.W k t := by unfold W; omega
  have hw' : L.W k (t-1) ≤ L.W k t := by unfold W; omega
  have cost := le_of_mul_le_mul_left
    (bound.trans (hw'.trans (le_mul_of_one_le_left (by omega) d))) (by omega)
  have inc := mul_le_mul_of_nonneg_left
    (show -L.M t ≤ L.W k t by unfold W; omega) (Int.natCast_nonneg a)
  exact ⟨bound, by linarith only [hw,cost,inc]⟩

/-- The first bound uses n arrivals. Reserving an arrival leaves n−1 instead. -/
theorem sharp_entries (hn : 0 < n) (prev : L.M (t-1) ≤ 0) (mono : L.M t ≤ L.M (t-1))
    (tests : L.SingleTests k R t) :
    (∀ i, -((n:ℤ)+2)*L.W k t ≤ (L.base (t-1) i).w) ∧
    (∀ j i, -((n:ℤ)+2)*L.W k t ≤ (L.upper j t i).w) ∧
    ∀ i, (L.base t i).v ≤ ((n:ℤ)+1)*L.W k t := by
  constructor
  · intro i
    rw [neg_mul]
    have := (L.entry_estimate hn prev mono (tests.outgoing i) (by simp; omega)).2
    omega
  constructor
  · intro j i
    rw [neg_mul]
    have := (L.entry_estimate hn prev mono (tests.higher j i) (by simp; omega)).2
    omega
  · intro i
    have h := (L.entry_estimate hn prev mono (tests.incoming i) (by simp; omega)).2
    rw [show ((n-1:ℕ):ℤ)+2 = (n:ℤ)+1 by omega] at h
    exact h

end Threshold.Levels
end Paper7
