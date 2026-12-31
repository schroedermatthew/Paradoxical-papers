import Paper7.MeetingLevels

/-! # Paper 7, Lemma 5. One path and the complete list of its physical inputs -/

noncomputable section
open Function Set Classical MeasureTheory Paper7.Layer Paper7.Threshold Paper7.Barrier
namespace Paper7.TreeGame
variable {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω]

structure Meetings (μ : Measure Ω) (p : EdgeField n) (g t : X n → Palette n) where
  vertex : ℕ → Ω → X n
  move : ℕ → Cyclic n → Ω → Ω
  borel : ∀ k, Measurable (vertex k)
  identity : ∀ k x, move k 1 x = x
  preserves : ∀ k b, MeasurePreserving (move k b) μ μ
  step : ∀ k x, turn (t (vertex k x)) (vertex k x) = vertex (k+1) x
  same : ∀ k b x, vertex (k+1) (move k b x) = vertex (k+1) x
  inputs : ∀ k x i, i ∈ (star (vertex (k+1) x)).inc ↔
    ∃ b, t (vertex k (move k b x)) = i
  ready : ∀ k x i, i ∈ (star (vertex k x)).inc → GoodEdge p g i (vertex k x)

variable {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
namespace Levels

theorem assemble (L : Levels p g) (R : Propagation p g t d) :
    ∃ (Y : Set (Label n)) (μ : Measure Y), IsProbabilityMeasure μ ∧
      Nonempty (Meetings μ p g t) := by
  obtain ⟨A⟩ := L.realize R
  let v := fun k (x : A.Y) => L.read (A.word k) x.val
  have col (k) (x : A.Y) : t (v k x) = L.color (A.word k) x.val (A.letter k) :=
    ((L.selected_iff R _ _ _).mp (A.chosen k _ x.property)).symm
  refine ⟨A.Y,A.μ,A.prob,⟨⟨v,A.move,fun k => (L.mr _).comp measurable_subtypeVal,
    A.move_one,A.preserves,?_,?_,?_,fun k x => A.valid k _ x.property⟩⟩⟩
  · intro k x
    rw [col]
    unfold v
    rw [A.extend,L.step]
  · intro k b x
    unfold v
    rw [A.act,A.extend]
    exact L.stable _ _ (arm_mem branchMap _ _ b) _
  · intro k x i
    simp only [col,A.act]
    unfold v
    rw [A.extend,L.parents]

end Levels

namespace Meetings
variable {μ : Measure Ω} (M : Meetings μ p g t)

/-- All n inputs are counted once by their physical edge colors. -/
def enumerate (k : ℕ) (x : Ω) : Cyclic n ≃ ↥(star (M.vertex (k+1) x)).inc := by
  let f := fun b => (⟨t (M.vertex k (M.move k b x)),(M.inputs k x _).mpr ⟨b,rfl⟩⟩ :
    ↥(star (M.vertex (k+1) x)).inc)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩)
  · intro i
    obtain ⟨b,h⟩ := (M.inputs k x i).mp i.property
    exact ⟨b,Subtype.ext h⟩
  · rw [Fintype.card_coe,Star.sizeIn]
    exact (Fintype.card_congr
      (Multiplicative.ofAdd.symm.trans (ZMod.finEquiv n).toEquiv.symm)).trans (Fintype.card_fin n)

theorem enumerate_apply (k : ℕ) (x : Ω) (b : Cyclic n) :
    (M.enumerate k x b).val = t (M.vertex k (M.move k b x)) := rfl

omit [NeZero n] in
theorem preceding (k : ℕ) (x : Ω) (b : Cyclic n) :
    turn (t (M.vertex k (M.move k b x))) (M.vertex (k+1) x) = M.vertex k (M.move k b x) := by
  have h := (M.step k (M.move k b x)).trans (M.same k b x)
  rw [← h,invol _ _]

omit [NeZero n] in
theorem law {E : Type} [MeasurableSpace E] (k : ℕ) (b : Cyclic n) (observe : X n → E)
    (hm : Measurable observe) :
    μ.map (observe ∘ M.vertex k ∘ M.move k b) = μ.map (observe ∘ M.vertex k) := by
  rw [← comp_assoc,← Measure.map_map (hm.comp (M.borel k)) (M.preserves k b).measurable,
    (M.preserves k b).map_eq]

end Meetings
end Paper7.TreeGame
