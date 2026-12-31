import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Compact
import Paper8.FiberAffine

/-! §8.3, Lemma 8. A partition of unity on the ambient space,
summing to one on the compact member and at most one everywhere,
extends the small correction directly. -/

open Set
namespace Paper8.Fiber

/-- Covering dimension at most d for a compact subset, using ambient
open covers. Multiplicity is counted only on K. An open cover of K
in the relative topology is the trace of such a cover. -/
def DimLE {P : Type} [TopologicalSpace P] (K : Set P) (d : ℕ) : Prop :=
  ∀ (I : Type) (U : I → Set P), (∀ i, IsOpen (U i)) → K ⊆ ⋃ i, U i →
    ∃ (J : Type) (_ : Fintype J) (W : J → Set P) (a : J → I),
      (∀ j, IsOpen (W j)) ∧ (K ⊆ ⋃ j, W j) ∧ (∀ j, W j ⊆ U (a j)) ∧
      ∀ x ∈ K, {j | x ∈ W j}.encard ≤ ↑(d+1)

variable {P : Type} [MetricSpace P] [CompactSpace P] {K : Set P} {d : ℕ}

theorem small_correction (hc : IsCompact K) (hd : DimLE K d)
    (F : P → Fin (d+1) → ℝ) (hf : Continuous F) {ε : ℝ} (he : 0 < ε) :
    ∃ u : C(P,Fin (d+1) → ℝ), ‖u‖ < ε ∧ ∀ x ∈ K, F x + u x ≠ 0 := by
  classical
  let r := ε / 2
  have hr : 0 < r := half_pos he
  let U (i : P) := F ⁻¹' Metric.ball (F i) r
  obtain ⟨J,fj,W,b,op,cov,sub,mult⟩ := hd P U (fun _ => Metric.isOpen_ball.preimage hf)
    (fun x _ => mem_iUnion.mpr ⟨x,show F x ∈ Metric.ball (F x) r from Metric.mem_ball_self hr⟩)
  obtain ⟨p,hp⟩ := PartitionOfUnity.exists_isSubordinate hc.isClosed W op cov
  let v (j : J) := F (b j)
  obtain ⟨a,ha,avoid⟩ := avoid_spans v hr
  let w (x : P) := ∑ j, p j x • (v j - F x)
  have hw : Continuous w := continuous_finsetSum _ fun j _ =>
    (p j).continuous.smul (continuous_const.sub hf)
  have supp (x : P) (j : J) (hj : p j x ≠ 0) : x ∈ W j :=
    hp j (subset_tsupport (p j) hj)
  refine ⟨⟨fun x => w x - a,hw.sub continuous_const⟩,?_,?_⟩
  · apply (ContinuousMap.norm_lt_iff _ he).mpr
    intro x
    have h (j : J) : ‖p j x • (v j - F x)‖ ≤ p j x * r := by
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg j x)]
      by_cases hj : p j x = 0
      · simp only [hj,zero_mul,le_refl]
      have hh : dist (F x) (v j) < r := sub j (supp x j hj)
      rw [dist_comm,dist_eq_norm] at hh
      exact mul_le_mul_of_nonneg_left hh.le (p.nonneg j x)
    have hsum := p.sum_le_one x
    rw [finsum_eq_sum_of_fintype] at hsum
    have hbound : ‖w x‖ ≤ r := calc
      _ ≤ ∑ j, ‖p j x • (v j - F x)‖ := norm_sum_le _ _
      _ ≤ ∑ j, p j x * r := Finset.sum_le_sum fun j _ => h j
      _ = (∑ j, p j x) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ r := mul_le_of_le_one_left hr.le hsum
    exact (norm_sub_le (w x) a).trans_lt
      ((add_lt_add_of_le_of_lt hbound ha).trans_eq (add_halves ε))
  · intro x hx
    change F x + (w x - a) ≠ 0
    rw [← add_sub_assoc, sub_ne_zero]
    have hsum : ∑ j, p j x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact p.sum_eq_one hx
    have h := affineCombination_mem_affineSpan_image hsum
      (s' := {j | x ∈ W j}) (fun j _ hj => by
        by_contra hn
        exact hj (supp x j hn)) v
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at h
    have eq : F x + w x = ∑ j, p j x • v j := by
      simp only [w,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul,
        add_sub_cancel]
    rw [eq]
    exact fun e => avoid _ (mult x hx) (e ▸ h)

end Paper8.Fiber
