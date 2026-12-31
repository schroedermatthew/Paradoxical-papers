import Paper9.TowerLedger
import Paper9.TowerQuota
import Paper9.TowerTiny

/-! An equal-mass test. Estimate the cost of the extremal
positive bases, then bound the mass of all unresolved bases
from the mass still carrying positive discrepancy. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns
variable {d : Columns G X} {N H k : ℕ} {δ η : ℝ}

structure Test (G X : Type) [Group G] [MetricSpace X] [MulAction G X]
    [MeasurableSpace X] where
  A : Set X
  B : Set X
  a : IsClopen A
  b : IsClopen B
  eq : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    μ.real A = μ.real B

def Small (G : Type) [Group G] [MulAction G X] [MeasurableSpace X]
    (D : Set X) (δ : ℝ) :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ → μ.real D ≤ δ

variable [MeasurableSpace X] (v : Test G X)

def side (d : Columns G X) (p : ℤ → Prop) := d.base ∩ {x | p (d.score v.A v.B x)}

structure Level (d : Columns G X) (N H k : ℕ) (δ : ℝ) : Prop where
  height : ∀ x, d.height x ≤ H
  bound : ∀ x, -(N : ℤ) ≤ d.score v.A v.B x ∧ d.score v.A v.B x ≤ N
  small : Small G (side v d (fun s => (k : ℤ) < s)) δ


variable [CompactSpace X] [TotallyDisconnectedSpace X]
    [BorelSpace X] [Countable G] [Nonempty X] [ContinuousConstSMul G X]
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]

omit [BorelSpace X] [Countable G] [Nonempty X] [ContinuousConstSMul G X] in
lemma side_cl (d : Columns G X) (p : ℤ → Prop) : IsClopen (side v d p) :=
  d.cl.inter (d.score_cl v.a v.b p)

lemma room (d : Columns G X) (p : IsClopen P)
    (q : ∀ x, qty d.T x P = quota k (d.score v.A v.B x)) :
    μ.real (side v d (fun s => s = ↑(k+1 : ℕ))) ≤ μ.real P := by
  let D := {x | d.score v.A v.B x = ↑(k+1 : ℕ)}
  have c : IsClopen D := d.score_cl v.a v.b (fun s => s = ↑(k+1 : ℕ))
  have s : Stable d.T D := fun _ _ h => by simp only [D,mem_ofPred_eq,d.score_same (A := v.A) (B := v.B) h]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ↑(k+1 : ℕ) by positivity)
  apply d.ledger v.a v.b c s (side_cl v _ _) p (inv_gtower d.t inferInstance)
    (v.eq _ inferInstance inferInstance)
  · intro x
    unfold side
    rw [d.score_qty (A := v.A) (B := v.B) (fun s => s = ↑(k+1 : ℕ))]
    by_cases e : x ∈ D
    · have u : d.score v.A v.B x = ↑(k+1 : ℕ) := e
      rw [ite_eq_left e,ite_eq_left u,u]
      simp
    have u : d.score v.A v.B x ≠ ↑(k+1 : ℕ) := e
    rw [ite_eq_right e,ite_eq_right u]
    simp
  intro x
  rw [q]
  by_cases e : x ∈ D
  · rw [ite_eq_left e]
    positivity
  rw [ite_eq_right e]
  by_cases lt : d.score v.A v.B x < 0
  · exact (quota_bounds k lt).1
  rw [quota_zero k (not_lt.mp lt)]
  simpa using not_lt.mp lt

lemma unresolved (z : Level v d N H 0 δ) :
    Small G (side v d (· ≠ 0)) ((N+1 : ℝ)*δ) := by
  let D := {x | d.score v.A v.B x < 0}
  have c : IsClopen D := d.score_cl v.a v.b (· < 0)
  have s : Stable d.T D := fun _ _ h => by simp only [D,mem_ofPred_eq,d.score_same (A := v.A) (B := v.B) h]
  intro ν hp hi
  let U := side v d (· < 0)
  let W := side v d (0 < ·)
  have bound : (↑(1 : ℕ) : ℝ) * ν.real U ≤ N * ν.real W := by
    apply d.ledger v.b v.a c s (side_cl v _ _) (side_cl v _ _) (inv_gtower d.t hi) (v.eq ν hp hi).symm
    · intro x
      unfold side
      rw [d.score_qty (A := v.A) (B := v.B) (· < 0)]
      by_cases e : x ∈ D
      · have u : d.score v.A v.B x < 0 := e
        rw [ite_eq_left e,ite_eq_left u]
        unfold score at *
        omega
      have u : ¬ d.score v.A v.B x < 0 := e
      rw [ite_eq_right e,ite_eq_right u]
      simp
    intro x
    have y := (z.bound x).2
    unfold side
    rw [d.score_qty (A := v.A) (B := v.B) (0 < ·)]
    simp only [D,mem_ofPred_eq,score] at *
    split_ifs <;> simp <;> omega
  have eq : side v d (· ≠ 0) = U ∪ W := by
    ext x
    simp only [U,W,side,mem_union,mem_inter_iff,mem_ofPred_eq]
    grind
  have p : ν.real W ≤ δ := by simpa only [Nat.cast_zero] using z.small ν hp hi
  rw [eq]
  apply (measureReal_union_le _ _).trans
  simp only [Nat.cast_one,one_mul] at bound
  have r := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg N)
  linarith only [bound,p,r]

end Columns
end Paper9.Tower
