import LampDimension.Incidence
import LampDimension.Priority

/-! # §4. Borel tests for the priorities in the two windows -/

open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m H M K Q : ℕ} {X : Type} [MulAction W X]
  [MeasurableSpace X] [MeasurableConstSMul W X] [MeasurableEq X]

theorem ticket_some (H : ℕ) (A : Finset (Frame m)) (P : X → X → Fin H → Prop)
    (mP : ∀ e : X → X, Measurable e → ∀ i, Measurable fun x => P x (e x) i) :
    Measurable fun x => ∃ y ∈ tickets H A x, P x y.1 y.2 := by
  have eq : (fun x => ∃ y ∈ tickets H A x, P x y.1 y.2) =
      fun x => ∃ y ∈ supp A x, ∃ i : Fin H, i.val < weight A x y ∧ P x y i := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨y,i⟩,h,b⟩
      exact ⟨y,support_ticket x _ h,i,mem_tickets.mp h,b⟩
    rintro ⟨y,_,i,h,b⟩
    exact ⟨(y,i),mem_tickets.mpr h,b⟩
  rw [eq]
  exact (listed_supp A).some measurable_id _ (fun e me =>
    Measurable.exists fun i => (measurableSet_lt measurable_const
      (weight_meas A e me)).mem.and (mP e me i))

theorem ticket_each (H : ℕ) (A : Finset (Frame m)) (P : X → X → Fin H → Prop)
    (mP : ∀ e : X → X, Measurable e → ∀ i, Measurable fun x => P x (e x) i) :
    Measurable fun x => ∀ y ∈ tickets H A x, P x y.1 y.2 := by
  simpa only [not_exists,not_and,not_not] using
    (ticket_some H A (fun x y i => ¬ P x y i) (fun e h i => (mP e h i).not)).not

theorem good_meas (I A : Finset (Frame m)) (f : X → Prio M H Q)
    (mf : Measurable f) (j : Fin M) :
    Measurable fun x => Prio.Good (tickets H I x) (tickets H A x) (fun y => f y j) := by
  have mf' (e : X → X) (me : Measurable e) (i : Fin H) :
      Measurable fun x => f (e x) j i :=
    (measurable_of_countable (fun t : Prio M H Q => t j i)).comp (mf.comp me)
  apply ticket_some H I (fun x y i =>
    ∀ z ∈ tickets H A x, z ≠ (y,i) → f y j i < f z.1 j z.2)
  intro e me i
  apply ticket_each H A (fun x z k => (z,k) ≠ (e x,i) → f (e x) j i < f z j k)
  intro d md k
  have e' : Measurable (fun x => (d x,k) = (e x,i)) := by
    simp only [Prod.mk.injEq]
    exact (md.eq me).and measurable_const
  exact e'.not.imp (measurableSet_lt (mf' e me i) (mf' d md k)).mem

theorem bad_meas (I A : Finset (Frame m)) (ε : ℝ) (f : X → Prio M H Q)
    (mf : Measurable f) :
    Measurable fun x => Prio.bad ε (tickets H I x) (tickets H A x) f := by
  have count := count_meas univ _ (fun i => (good_meas I A f mf i).not)
  convert (measurable_of_countable (fun t : ℕ => ε*M < (t:ℝ))).comp count using 1
  funext x
  unfold Prio.bad
  dsimp only [Function.comp_apply]
  congr 3
  ext
  simp

end LampDimension.Routes
