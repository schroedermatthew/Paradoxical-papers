import PadicSeparation.Limits
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # §4.3. Deductions from the estimates of Lemma 4 and Proposition 5 -/
noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]

/-- The three estimates entering §4.3, explicitly assumed in this module. -/
def Estimates (μ : Measure ℤ_[p]) :=
  ∀ a : ℝ, 0 ≤ a → ∀ τ : ℝ, a+1 < τ → ∃ A : Set ℤ_[p],
    μ A = 0 ∧ dimH A ≤ ENNReal.ofReal ((a+1)/τ) ∧
    ∀ x ∉ A, L a x ≤ ENNReal.ofReal (τ+a+1)

variable {μ : Measure ℤ_[p]} (h : Estimates μ)
include h

theorem dimension_of_estimates {a c : ℝ} (ha : 0 ≤ a) (hc : 2*a+2 < c) :
    dimH {x : ℤ_[p] | ENNReal.ofReal c ≤ L a x} ≤ ENNReal.ofReal ((a+1)/(c-a-1)) := by
  by_contra! gt
  obtain ⟨s,_,lo,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp gt
  have pos := ENNReal.ofReal_pos.mp (zero_le.trans_lt lo)
  have den : 0 < c-a-1 := by linarith
  have lt := (ENNReal.ofReal_lt_ofReal_iff pos).mp lo
  have gap : (a+1)/s < c-a-1 := by
    rw [div_lt_iff₀ pos,mul_comm]
    exact (div_lt_iff₀ den).mp lt
  obtain ⟨τ,ht,hc'⟩ := exists_between (max_lt (show a+1 < c-a-1 by linarith) gap)
  obtain ⟨ht,hs⟩ := max_lt_iff.mp ht
  obtain ⟨A,_,dim,up⟩ := h a ha τ ht
  have sub : {x : ℤ_[p] | ENNReal.ofReal c ≤ L a x} ⊆ A := by
    intro x hx
    by_contra out
    exact ((ENNReal.ofReal_lt_ofReal_iff (show 0 < c by linarith)).mpr
      (show τ+a+1 < c by linarith)).not_ge (le_trans hx (up x out))
  have lower : (a+1)/τ < s := by
    rw [div_lt_iff₀ (show 0 < τ by linarith),mul_comm]
    exact (div_lt_iff₀ pos).mp hs
  exact hi.not_ge ((dimH_mono sub).trans (dim.trans (ENNReal.ofReal_le_ofReal lower.le)))

theorem common_exception_of_estimates :
    ∃ E : Set ℤ_[p], dimH E = 0 ∧ ∀ x ∉ E, ∀ a : ℝ, 0 ≤ a → L a x ≠ ∞ := by
  let S (n : ℕ) := {x : ℤ_[p] | L n x = ∞}
  have zero (n : ℕ) : dimH (S n) = 0 := by
    by_contra ne
    obtain ⟨s,_,hs,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr ne)
    have pos := ENNReal.ofReal_pos.mp hs
    have np := Nat.cast_nonneg (α := ℝ) n
    obtain ⟨c,hc⟩ := exists_gt (max (2*(n:ℝ)+2) ((n:ℝ)+1+((n:ℝ)+1)/s))
    obtain ⟨hc,hh⟩ := max_lt_iff.mp hc
    have sub : S n ⊆ {x : ℤ_[p] | ENNReal.ofReal c ≤ L n x} := by
      intro x hx
      change _ ≤ L n x
      rw [show L n x = ∞ from hx]
      exact le_top
    have lower : ((n:ℝ)+1)/(c-n-1) < s := by
      rw [div_lt_iff₀ (show 0 < c-n-1 by linarith),mul_comm]
      exact (div_lt_iff₀ pos).mp (show ((n:ℝ)+1)/s < c-n-1 by linarith)
    exact hi.not_ge ((dimH_mono sub).trans ((dimension_of_estimates h np hc).trans
      (ENNReal.ofReal_le_ofReal lower.le)))
  refine ⟨⋃ n, S n,by simp [dimH_iUnion,zero],?_⟩
  intro x out a _ eq
  obtain ⟨n,hn⟩ := exists_nat_gt a
  have le : L a x ≤ L n x := L_mono x hn.le
  rw [eq] at le
  exact out (Set.mem_iUnion.mpr ⟨n,top_unique le⟩)

theorem simultaneous_of_estimates :
    ∀ᵐ x ∂μ, ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ≤ L a x ∧ L a x ≤ ENNReal.ofReal (2*a+2) := by
  have aux (a : ℝ) (ha : 0 ≤ a) : ∀ᵐ x ∂μ, L a x ≤ ENNReal.ofReal (2*a+2) := by
    have approx (n : ℕ) : ∀ᵐ x ∂μ, L a x ≤ ENNReal.ofReal (a+1+1/((n:ℝ)+1)+a+1) := by
      obtain ⟨A,null,_,up⟩ := h a ha (a+1+1/((n:ℝ)+1))
        (lt_add_of_pos_right _ (by positivity))
      filter_upwards [show ∀ᵐ x ∂μ, x ∉ A from by simpa [ae_iff] using null] with x out
      exact up x out
    filter_upwards [ae_all_iff.mpr approx] with x hx
    by_contra! gt
    obtain ⟨s,_,lo,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp gt
    have gap := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp lo
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr gap)
    exact hi.not_ge ((hx n).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  let Q := {q : ℚ // 0 ≤ (q:ℝ)}
  filter_upwards [ae_all_iff.mpr (fun q : Q => aux q.val q.prop)] with x hx
  intro a ha
  refine ⟨theorem1_left x ha,?_⟩
  by_contra! gt
  obtain ⟨s,_,lo,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp gt
  have gap := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp lo
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < (s-2)/2 by linarith)
  have le : L a x ≤ L q x := L_mono x hq.le
  exact hi.not_ge (le.trans ((hx ⟨q,ha.trans hq.le⟩).trans
    (ENNReal.ofReal_le_ofReal (show 2*(q:ℝ)+2 ≤ s by linarith))))

end PadicSeparation
