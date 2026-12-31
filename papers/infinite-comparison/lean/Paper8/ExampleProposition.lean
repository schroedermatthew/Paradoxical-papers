import Paper8.ExampleCircle
import Paper8.ExamplePlane
import Paper8.ExampleEndpoints

/-! §11. The label conclusions of Proposition 10 on one common space. -/

open Paper8.Rotate
noncomputable section
namespace Paper8.Plane

variable {X : Type} [MulAction Q X] [TopologicalSpace X] [CompactSpace X]
    [ContinuousConstSMul Q X] [Nonempty X]

theorem unbounded (hm : MulAction.IsMinimal Q X)
    (t : ℝ) (ht : Irrational t) (r : ℕ) :
    let _ := smallAction X (t : Rotate.Circle)
    ∃ O : Set (X × (V → Rotate.Circle)), IsOpen O ∧ O.Nonempty ∧ r < mπ πH O := by
  let _ := smallAction X (t : Rotate.Circle)
  let ℓ := 1 / ((r:ℝ)+1)
  have hl : 0 < ℓ := by unfold ℓ; positivity
  have hr : (r:ℝ)*ℓ ≤ 1 := by
    unfold ℓ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < r+1)]
    linarith
  let A := Metric.ball (0 : Rotate.Circle) (ℓ/2)
  let U (v : V) := {y : X × (V → Rotate.Circle) | y.2 v ∈ A}
  have ho (v : V) : IsOpen (U v) := Metric.isOpen_ball.preimage
    ((continuous_apply v).comp continuous_snd)
  have h0 : (0 : Rotate.Circle) ∈ A := Metric.mem_ball_self (by positivity : 0 < ℓ/2)
  have hn : (U e₁ ∩ U e₂).Nonempty := ⟨(Classical.arbitrary X,fun _ => 0),h0,h0⟩
  refine ⟨_,(ho e₁).inter (ho e₂),hn,lower (t : Rotate.Circle) (Rotate.dense t ht) hm r
    (open_arc_obstruction _ 0 r hr hl) large distinct ((ho e₁).inter (ho e₂)) hn ?_⟩
  intro y h q
  rcases large_mem q with eq|eq
  · rw [eq]; exact h.1
  · rw [eq]; exact h.2

/-- Both actions use exactly the same first factor, rotation and sites. -/
theorem proposition10_labels (hm : MulAction.IsMinimal Q X)
    (t : ℝ) (ht : Irrational t) :
    let _ := smallAction X (t : Rotate.Circle)
    let _ := fullAction X (t : Rotate.Circle)
    (∀ r : ℕ, ∃ O : Set (X × (V → Rotate.Circle)), IsOpen O ∧ O.Nonempty ∧ r < mπ πH O) ∧
    (∀ O : Set (X × (V → Rotate.Circle)), IsOpen O → O.Nonempty → mπ π₀ O = 1) :=
  ⟨unbounded hm t ht,fun _ => multiplicity_one _ (Rotate.dense t ht) hm⟩

end Paper8.Plane
