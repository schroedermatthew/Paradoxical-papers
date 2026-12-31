import FiniteDeadlines.Schedules
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.LiminfLimsup

/-! §§1.1, 2.2 and 4.1. Largest cell and collision scores on the finite image
of the sample. All support addresses contribute, even with stabilizers. -/

namespace FiniteDeadlines
open Finset Filter
open scoped Classical
noncomputable section

/-- A finitely supported probability, with weights indexed by its support. -/
structure Sample (G : Type*) where
  support : Finset G
  weight : G → ℝ
  pos : ∀ g ∈ support, 0 < weight g
  outside : ∀ g ∉ support, weight g = 0
  total : ∑ g ∈ support, weight g = 1

variable {G X : Type*} [Group G] [MulAction G X]

namespace Sample
variable (μ : Sample G) (R : Setoid X) (x : X)

def cells : Finset (Set X) := μ.support.image fun g => cell R (g • x)

theorem cells_nonempty : (μ.cells R x).Nonempty := by
  have hn : μ.support.Nonempty := by
    by_contra! h
    have e := μ.total
    simp [h] at e
  exact hn.image _

def mass (C : Set X) : ℝ := ∑ g ∈ μ.support, if g • x ∈ C then μ.weight g else 0

/-- Equation (2), evaluated only on cells meeting the sample. -/
def M : ℝ := (μ.cells R x).sup' (μ.cells_nonempty R x) (μ.mass x)

def Q : ℝ := ∑ C ∈ μ.cells R x, μ.mass x C ^ 2

theorem mass_nonneg (C : Set X) : 0 ≤ μ.mass x C := by
  apply sum_nonneg
  intro g hg
  split
  · exact (μ.pos g hg).le
  · exact le_rfl

theorem mass_off_sample (y : X) (hy : cell R y ∉ μ.cells R x) :
    μ.mass x (cell R y) = 0 := by
  apply sum_eq_zero
  intro g hg
  exact ite_eq_right fun h => hy (mem_image.mpr ⟨g, hg, (cell_eq (show R y (g • x) from h)).symm⟩)

/-- Combining addresses into cells preserves the total mass. -/
theorem mass_sum : ∑ C ∈ μ.cells R x, μ.mass x C = 1 := by
  unfold mass
  rw [sum_comm, ← μ.total]
  refine sum_congr rfl fun g hg => ?_
  have hc : cell R (g • x) ∈ μ.cells R x := mem_image.mpr ⟨g, hg, rfl⟩
  rw [sum_eq_single_of_mem (cell R (g • x)) hc]
  · exact ite_eq_left ((R.refl _) : R (g • x) (g • x))
  · intro C hC ne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hC
    exact ite_eq_right fun h => ne (cell_eq (show R (a • x) (g • x) from h))

/-- Equation (3). -/
theorem score_bounds : μ.M R x ^ 2 ≤ μ.Q R x ∧ μ.Q R x ≤ μ.M R x := by
  constructor
  · obtain ⟨C, hC, e⟩ := (μ.cells R x).exists_mem_eq_sup' (μ.cells_nonempty R x) (μ.mass x)
    unfold M
    rw [e]
    exact single_le_sum (f := fun D => μ.mass x D ^ 2) (fun _ _ => sq_nonneg _) hC
  · calc
      μ.Q R x ≤ ∑ C ∈ μ.cells R x, μ.M R x * μ.mass x C := by
        apply sum_le_sum
        intro C hC
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_sup' (μ.mass x) hC) (μ.mass_nonneg x C)
      _ = μ.M R x := by rw [← mul_sum, μ.mass_sum R x, mul_one]

/-- §2.2. If at most d+1 cells carry the sample, both scores reach the stated share. -/
theorem share (d : ℕ) (h : (μ.cells R x).card ≤ d+1) :
    1 / ((d:ℝ)+1) ≤ μ.M R x ∧ 1 / ((d:ℝ)+1) ≤ μ.Q R x := by
  have hs := sum_mul_sq_le_sq_mul_sq (μ.cells R x) (μ.mass x) (fun _ => (1 : ℝ))
  have hq : 1 ≤ μ.Q R x * ((μ.cells R x).card : ℝ) := by
    simpa [Q, μ.mass_sum R x] using hs
  have hc : ((μ.cells R x).card : ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast h
  have hn : 0 ≤ μ.Q R x := sum_nonneg fun _ _ => sq_nonneg _
  have pos : 0 < (d:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have e := (div_le_iff₀ pos).mpr (hq.trans (mul_le_mul_of_nonneg_left hc hn))
  exact ⟨e.trans (μ.score_bounds R x).2, e⟩

/-- A captured sample occupies one cell and has both scores equal to one. -/
theorem full_scores (h : Captures R μ.support x) : μ.M R x = 1 ∧ μ.Q R x = 1 := by
  have e : μ.cells R x = {cell R x} := by
    ext C
    rw [mem_singleton]
    constructor
    · intro hc
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hc
      exact (cell_eq (h g hg)).symm
    · rintro rfl
      obtain ⟨C, hc⟩ := μ.cells_nonempty R x
      obtain ⟨g, hg, _⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨g, hg, (cell_eq (h g hg)).symm⟩
  have hm : μ.mass x (cell R x) = 1 := by simpa [e] using μ.mass_sum R x
  simp [M, Q, e, hm]

end Sample

variable [MeasurableSpace X] [StandardBorelSpace X] [Countable G] [MeasurableConstSMul G X]

/-- Theorem C, forward implication. The same increasing admissible exhaustion
and strictly increasing Borel deadlines give mass one and both positive lower limits.
The construction works for every sequence of fixed finite probabilities. -/
theorem theoremC_forward (μ : ℕ → Sample G) (hf : Hyperfinite G X) :
    ∃ (P : ℕ → Setoid X) (t : ℕ → X → ℕ),
      Tower G P ∧ Exhausts G P ∧ (∀ i x, (cell (P i) x).ncard ≤ i+1) ∧
      (∀ n, Measurable (t n)) ∧ (∀ x, StrictMono fun n => t n x) ∧ Agrees G t ∧
      (∀ n x, 0 < t n x ∧ Captures (P (t n x)) (μ n).support x ∧
        (μ n).M (P (t n x)) x = 1 ∧ (μ n).Q (P (t n x)) x = 1) ∧
      ∀ x, 0 < liminf (fun n => (μ n).M (P (t n x)) x) atTop ∧
        0 < liminf (fun n => (μ n).Q (P (t n x)) x) atTop := by
  obtain ⟨P, h, ex, bound⟩ := bounded_exhaustion hf
  obtain ⟨t, ht, hinc, ha, hit⟩ := capture_schedule h ex (fun n => (μ n).support)
  have full (n x) := (μ n).full_scores _ _ (hit n x).2
  refine ⟨P, t, h, ex, bound, ht, hinc, ha, fun n x =>
    ⟨(hit n x).1, (hit n x).2, full n x⟩, ?_⟩
  intro x
  simp [fun n => (full n x).1, fun n => (full n x).2, liminf_const]

end
end FiniteDeadlines
