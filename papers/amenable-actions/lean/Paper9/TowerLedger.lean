import Paper9.TowerCount

/-! Sum discrepancy inequalities on two complementary collections
of classes. Equality of the masses of the tests cancels the two
signed contributions. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns
variable (d : Columns G X) [CompactSpace X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma ledger (a : IsClopen A) (b : IsClopen B) (c : IsClopen D)
    (s : Stable d.T D) (e : IsClopen E) (p : IsClopen P) (hi : Invariant d.T μ)
    (balance : μ.real A = μ.real B) (i j : ℕ)
    (low : ∀ x, (i : ℤ) * qty d.T x E ≤ if x ∈ D then d.score A B x else 0)
    (high : ∀ x, 0 ≤ (if x ∈ D then 0 else d.score A B x) + (j : ℤ) * qty d.T x P) :
    (i : ℝ) * μ.real E ≤ (j : ℝ) * μ.real P := by
  have l := real_counts d.t.tower hi e (a.inter c) (b.inter c) i (-1) 1 (fun x => by
    rw [cut_qty s,cut_qty s]
    have y := low x
    unfold score at y
    by_cases h : x ∈ D
    · rw [ite_eq_left h] at y
      have v : (i : ℝ) * qty d.T x E ≤ (qty d.T x A : ℝ) - qty d.T x B := by exact_mod_cast y
      simp only [ite_eq_left h]
      linarith only [v]
    rw [ite_eq_right h] at y
    have v : (i : ℝ) * qty d.T x E ≤ 0 := by exact_mod_cast y
    simpa [h] using v)
  have out : Stable d.T Dᶜ := fun _ _ h => not_congr (s h)
  have r := real_counts d.t.tower hi p (a.inter c.compl) (b.inter c.compl)
      (-(j : ℝ)) (-1) 1 (fun x => by
    rw [cut_qty out,cut_qty out]
    have y := high x
    unfold score at y
    by_cases h : x ∈ D
    · simp only [mem_compl_iff,ite_eq_right (not_not.mpr h)]
      have v : (0 : ℝ) ≤ j * (qty d.T x P : ℝ) := by positivity
      simp only [Nat.cast_zero]
      linarith only [v]
    rw [ite_eq_right h] at y
    have v : (0 : ℝ) ≤ ((qty d.T x A : ℝ) - qty d.T x B) + j * qty d.T x P := by
      exact_mod_cast y
    simp only [mem_compl_iff,ite_eq_left h]
    linarith only [v])
  have split (V : Set X) (v : IsClopen V) : μ.real V = μ.real (V ∩ D) + μ.real (V ∩ Dᶜ) := by
    rw [← measureReal_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (v.inter c.compl).isOpen.measurableSet,← inter_union_distrib_left,union_compl_self,inter_univ]
  linarith only [l,r,split _ a,split _ b,balance]

lemma enough {H : ℕ} (hi : Invariant d.T μ) (bound : ∀ x, d.height x ≤ H) :
    1 ≤ H * μ.real d.base := by
  have s := real_counts d.t.tower hi isClopen_univ d.cl isClopen_univ
    1 (-(H : ℝ)) 0 (fun x => by
      rw [d.base_qty]
      simp only [qty,inter_univ]
      have v : ((fiber d.T x).ncard : ℝ) ≤ H := Nat.cast_le.mpr (bound _)
      simp only [Nat.cast_one]
      linarith only [v])
  rw [probReal_univ] at s
  linarith only [s]

end Columns
end Paper9.Tower
