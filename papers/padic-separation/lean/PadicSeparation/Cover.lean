import PadicSeparation.Radius
import PadicSeparation.Tails

/-! §4.1. The precise exceptional set in Lemma 4 and its two bounds. -/
open Set MeasureTheory Metric Filter Polynomial
open scoped ENNReal Classical
noncomputable section
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Index (p : ℕ) [Fact p.Prime] (a : ℝ) (k : ℕ) :=
  Σ n : Fin (2^k+1), ↥(centers p a (2^k) n.val)

def cover (a τ : ℝ) (k : ℕ) (i : Index p a k) := disk τ k i.1.val i.2.val

def exceptional (p : ℕ) [Fact p.Prime] (a τ : ℝ) : Set ℤ_[p] :=
  limsup (fun k => ⋃ i, cover (p := p) a τ k i) atTop

theorem mem_exceptional {a τ : ℝ} {x : ℤ_[p]} :
    x ∈ exceptional p a τ ↔ ∃ᶠ k : ℕ in atTop, ∃ F : ℤ[X],
      1 ≤ F.natDegree ∧ F.natDegree ≤ 2^k ∧ F.IsPrimitive ∧ Irreducible F ∧
      M F ≤ bound a (2^k) ∧ ∃ y : ℤ_[p], aeval y F = 0 ∧
        (depth p τ k F.natDegree : ℕ∞) ≤ ν (x-y) := by
  rw [exceptional,mem_limsup_iff_frequently_mem]
  apply frequently_congr
  filter_upwards with k
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨n,y⟩,hy⟩
    obtain ⟨F,d,l,u,i,b,z⟩ := (mem_centers p).mp y.prop
    rw [← d] at l
    exact ⟨F,l,d.le.trans (Nat.le_of_lt_succ n.prop),u,i,b,y.val,z,by rw [d]; exact hy⟩
  · rintro ⟨F,l,d,u,i,b,y,z,v⟩
    have m : y ∈ centers p a (2^k) F.natDegree :=
      (mem_centers p).mpr ⟨F,rfl,l,u,i,b,z⟩
    exact ⟨⟨⟨_,Nat.lt_succ_of_le d⟩,⟨y,m⟩⟩,v⟩

theorem cover_sum {a τ C s : ℝ} (h : FactorCount a C) (hc : 0 ≤ C)
    (hs : a+1 < τ*s) (f : Set ℤ_[p] → ℝ≥0∞)
    (bd : ∀ k n (x : ℤ_[p]), f (disk τ k n x) ≤
      ENNReal.ofReal ((((2:ℝ)^k)^(-τ*s))^evenAbove n)) :
    ∑' k, ∑' i, f (cover a τ k i) ≠ ∞ := by
  refine ne_top_of_le_ne_top (cost_ne_top hc (sub_neg.mpr hs)) (tsum_le_tsum fun k => ?_)
  unfold cover cost
  rw [tsum_sigma (β := fun n : Fin (2^k+1) => ↥(centers p a (2^k) n.val))
    (fun n i => f (disk τ k n.val i.val)),tsum_fintype,
    ← Fin.sum_univ_eq_sum_range (fun n : ℕ => (n:ℝ) * (C*((2:ℝ)^k)^(a+1-τ*s))^evenAbove n),
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  exact Finset.sum_le_sum fun n _ => by_degree h (Nat.le_of_lt_succ n.prop) f (bd k n.val)

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
variable {a τ C : ℝ}

theorem lemma4_dim (ha : 0 ≤ a) (ht : a+1 < τ) (hc : 0 ≤ C) (h : FactorCount a C) :
    dimH (exceptional p a τ) ≤ ENNReal.ofReal ((a+1)/τ) := by
  by_contra! gt
  obtain ⟨s,_,lo,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp gt
  have pos := ENNReal.ofReal_pos.mp (zero_le.trans_lt lo)
  have gap := (ENNReal.ofReal_lt_ofReal_iff pos).mp lo
  have hs : a+1 < τ*s := by rwa [mul_comm, ← div_lt_iff₀ (show 0 < τ by linarith)]
  have fin := cover_sum (p := p) (τ := τ) h hc hs (fun A => ediam A ^ s)
    (fun k n x => disk_bound pos.le k n x)
  have zero := tail_cover (cover (p := p) a τ) pos fin
  have t : (↑(Real.toNNReal s) : ℝ≥0∞) < dimH (exceptional p a τ) := hi
  have inf := hausdorffMeasure_of_lt_dimH t
  rw [Real.coe_toNNReal _ pos.le,exceptional,zero] at inf
  exact ENNReal.zero_ne_top inf

theorem lemma4_null (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (ht : a+1 < τ) (hc : 0 ≤ C) (h : FactorCount a C) :
    μ (exceptional p a τ) = 0 := by
  have fin := cover_sum (p := p) h hc (show a+1 < τ*1 by simpa) μ (by
    intro k n x
    rw [disk,cyl_measure,mul_one]
    exact ENNReal.ofReal_le_ofReal (radius_le _ _ _))
  exact measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top fin
    (tsum_le_tsum fun k => measure_iUnion_le (fun i => cover a τ k i)))

end PadicSeparation
