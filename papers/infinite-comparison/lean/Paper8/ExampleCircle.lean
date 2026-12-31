import Paper8.ExampleGrid
import Paper8.ExampleArcLower
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! §10.1. Sharp number of moves sharing a label for an open arc.
This argument works over every compact minimal first factor. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.Rotate

theorem dense (t : ℝ) (ht : Irrational t) :
    DenseRange fun n : ℤ => n • (t : Circle) := by
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  rwa [div_one]

theorem cover_arc (θ c : Circle) (ht : DenseRange fun n : ℤ => n • θ)
    {ℓ : ℝ} {k : ℕ} (hk : 0 < k) (h : 1 / (k : ℝ) < ℓ) :
    ∃ n : Fin k → ℤ, ∀ x : Circle, ∃ i, x + n i • θ ∈ Metric.ball c (ℓ/2) := by
  let δ := ℓ / 2 - 1 / 2 / k
  have hpos : 0 < δ := by
    unfold δ
    rw [div_right_comm (1 : ℝ) 2]
    linarith
  let P (i : Fin k) : Circle := ((i.val : ℝ) / k : ℝ)
  choose n hn using fun i => ht.exists_mem_open
    (Metric.isOpen_ball (x := P i) (ε := δ)) (Metric.nonempty_ball.mpr hpos)
  refine ⟨n,fun x => ?_⟩
  obtain ⟨i,hi⟩ := grid hk (c-x)
  refine ⟨i,?_⟩
  rw [Metric.mem_ball,dist_comm,← dist_sub_right _ _ x,add_sub_cancel_left]
  have h' := Metric.mem_ball.mp (hn i)
  rw [dist_comm] at h'
  exact (dist_triangle _ (P i) _).trans_lt ((add_lt_add_of_le_of_lt hi h').trans_eq
    (add_sub_cancel _ _))

/-- Open arcs are balls in the circle metric. The strict term +1 is
needed even when the reciprocal of the arc length is an integer. -/
theorem arc_formula (Q X : Type) [Group Q] [MulAction Q X] [TopologicalSpace X]
    [CompactSpace X] [ContinuousConstSMul Q X] [Nonempty X] (hm : MulAction.IsMinimal Q X)
    (t : ℝ) (ht : Irrational t) (c : Circle) {ℓ : ℝ} (hl : 0 < ℓ) :
    let _ := action X Q (t : Circle) (MonoidHom.id Q)
    mπ (label (MonoidHom.id Q) Q) {y : X × (Q → Circle) | y.2 1 ∈ Metric.ball c (ℓ/2)}
      = ⌊1/ℓ⌋₊ + 1 := by
  let θ : Circle := t
  let ρ := MonoidHom.id Q
  let _ := action X Q θ ρ
  let O := {y : X × (Q → Circle) | y.2 1 ∈ Metric.ball c (ℓ/2)}
  let r := ⌊1/ℓ⌋₊
  let k := r+1
  change mπ (label ρ Q) O = k
  have hθ := dense t ht
  apply le_antisymm
  · have hk : 0 < k := Nat.succ_pos _
    have h : 1 / (k : ℝ) < ℓ := by
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < k),mul_comm,← div_lt_iff₀ hl]
      simpa [k,r] using Nat.lt_floor_add_one (1/ℓ)
    obtain ⟨n,hn⟩ := cover_arc θ c hθ hk h
    choose z hz using fun i => finite_lamps (fun _ : Fin 1 => (1 : Q))
      (Function.injective_of_subsingleton _) (fun _ => n i)
    let g (i : Fin k) : Wreath Z Q Q := ⟨z i,1⟩
    let F := univ.image g
    have hc : ReturnCover F O := by
      intro y
      obtain ⟨i,hi⟩ := hn (y.2 1)
      refine ⟨g i,mem_image_of_mem _ (mem_univ i),?_⟩
      change y.2 ((1:Q)⁻¹ • (1:Q)) + ((z i).val 1).toAdd • θ ∈ Metric.ball c (ℓ/2)
      rw [inv_one,one_smul,hz i 0]
      exact hi
    refine (mπ_le (label ρ Q) hc).trans ((repetitions_le_iff _ _ _).mpr (fun q =>
      (card_filter_le _ _).trans (card_image_le.trans ?_)))
    simp
  · have hr : (r:ℝ) * ℓ ≤ 1 := (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
    have ho : IsOpen O := Metric.isOpen_ball.preimage ((continuous_apply 1).comp continuous_snd)
    have hn : O.Nonempty := ⟨(Classical.arbitrary X,fun _ => c),by
      change c ∈ Metric.ball c (ℓ/2)
      exact Metric.mem_ball_self (by positivity)⟩
    have inj : Function.Injective (fun q : Q => q⁻¹ • (1:Q)) := by
      simpa only [smul_eq_mul,mul_one] using (inv_injective (G := Q))
    exact lower θ hθ hm r (open_arc_obstruction θ c r hr hl) _ inj ho hn (fun _ h _ => h)

end Paper8.Rotate
