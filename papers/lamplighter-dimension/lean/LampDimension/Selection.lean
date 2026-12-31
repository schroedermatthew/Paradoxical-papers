import LampDimension.Spread
import LampDimension.Priority

/-! §4. A measurable choice from the available tickets. The description also gives
the height of the chosen move. No order on the orbit is required. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [MulAction W X]
  [MeasurableConstSMul W X] {A : Finset (Frame m)} {Q : ℕ}

def Selects (A : Finset (Frame m)) (f : X → Fin H → Fin Q) (y : X → X) (j : X → ℤ) :=
  ∀ x, (∃ d ∈ A, y x = land x d ∧ j x = d.1) ∧
    ∀ z ∈ tickets H A x,
      (∀ v ∈ tickets H A x, v ≠ z → f z.1 z.2 < f v.1 v.2) → y x = z.1

def score (A : Finset (Frame m)) (f : X → Fin H → Fin Q) (x : X)
    (d : ↥A × Fin H) : ℕ :=
  let y := land x d.1.val
  if d.2.val < weight A x y then (f y d.2).val else Q

omit [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul W X] in
theorem strict_choice (f : X → Fin H → Fin Q) (x : X) (d : ↥A × Fin H)
    (best : ∀ i, score A f x d ≤ score A f x i)
    (z : X × Fin H) (hz : z ∈ tickets H A x)
    (least : ∀ v ∈ tickets H A x, v ≠ z → f z.1 z.2 < f v.1 v.2) :
    land x d.1.val = z.1 := by
  have ok := mem_tickets.mp hz
  obtain ⟨j,hj,eq⟩ := has_land ((Nat.zero_le _).trans_lt ok)
  have le := best (⟨j,hj⟩,z.2)
  simp only [score,eq,ite_eq_left ok] at le
  split at le
  · rename_i good
    by_contra ne
    have t := least (land x d.1.val,d.2) (mem_tickets.mpr good)
      (fun e => ne (congrArg Prod.fst e))
    exact (not_lt_of_ge le) t
  exact ((f z.1 z.2).isLt.not_ge le).elim

omit [StandardBorelSpace X] in
theorem select (hA : 0 < A.card) (hH : 0 < H) (f : X → Fin H → Fin Q)
    (hf : Measurable f)
    (hw : ∀ d : Frame m, Measurable fun x : X => weight A x (land x d)) :
    ∃ (y : X → X) (j : X → ℤ), Measurable y ∧ Measurable j ∧ Selects A f y j := by
  let I := ↥A × Fin H
  have : Nonempty I :=
    ⟨⟨(card_pos.mp hA).choose,(card_pos.mp hA).choose_spec⟩,⟨0,hH⟩⟩
  choose win _ best using fun v : I → ℕ => exists_min_image univ v univ_nonempty
  have mv : Measurable (score A f) := by
    apply measurable_pi_iff.mpr
    intro d
    have my : Measurable (fun x : X => land x d.1.val) := measurable_const_smul _
    have mb : Measurable (fun x : X => (f (land x d.1.val) d.2).val) :=
      (measurable_of_countable (fun z : Fin H → Fin Q => (z d.2).val)).comp (hf.comp my)
    exact Measurable.ite (measurableSet_lt measurable_const (hw _)) mb measurable_const
  let y : X × (I → ℕ) → X := fun t => land t.1 (win t.2).1.val
  have my : Measurable y := measurable_from_prod_countable_left
    (fun u => measurable_const_smul (act (win u).1.val))
  refine ⟨fun x => y (x,score A f x),fun x => (win (score A f x)).1.val.1,
    my.comp (measurable_id.prodMk mv),
    (measurable_of_countable (fun v => (win v).1.val.1)).comp mv,fun x => ?_⟩
  exact ⟨⟨_,(win (score A f x)).1.prop,rfl,rfl⟩,strict_choice f x _
    (fun i => best _ i (mem_univ _))⟩

end LampDimension.Routes
