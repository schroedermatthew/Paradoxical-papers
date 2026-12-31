import RandomFinitePartitions.Uniform

/-! # §3.2. A boundary case where the label construction is unconditional -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

variable {B : Geometry E} {r S : ℕ}

/-- One label suffices if every support ball contains the same point. -/
theorem rounding_center {z : X} (h : ∀ x, z ∈ B.W S x) : Rounding B r S := by
  intro p _ δ e
  refine ⟨{
    n := 1
    m := 1
    pos := by decide
    U := fun _ => {0}
    size := fun _ => Finset.card_singleton _
    test := measurable_const
    center := fun _ _ => z
    borel := fun _ => measurable_const
    near := fun x _ _ => h x
    shared := fun _ _ _ _ _ _ => rfl
    cost := ?_ }⟩
  intro x y _
  simpa [different] using add_nonneg (p.defect_nonneg x y) e.le

theorem common_center [StandardBorelSpace X] {z : X} (h : ∀ x, z ∈ B.W S x) :
    opt (GlobalParts B r (2*S)) = 0 ∧ opt (BorelRows B r S) = 0 := by
  let p : Kernel E := {
    p := fun _ v => if v = z then 1 else 0
    test := Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      measurable_const measurable_const
    pos := fun _ _ => ite_nonneg zero_le_one le_rfl
    total := fun x => by simpa using (hasSum_ite_eq z (1:ℝ))
    sub := fun x v n => ite_eq_right fun (e : v = z) => n (e.symm ▸ B.sub S x z (h x)) }
  have rows : BorelRows B r S 0 := by
    refine ⟨le_rfl,p,?_,?_⟩
    · intro x v n
      exact ite_eq_right fun (e : v = z) => n (e.symm ▸ h x)
    intro x y _
    simp [Kernel.defect,p]
  have a : opt (BorelRows B r S) = 0 :=
    le_antisymm (below (fun _ p => p.1) rows) (nonneg (fun _ p => p.1) rows)
  obtain ⟨l,u⟩ := proposition3_second (r := r) (rounding_center h)
  refine ⟨le_antisymm ?_ (nonneg (fun _ p => p.1) (singletons B _ _)),a⟩
  simpa [a,phi] using l.trans u

#print axioms common_center

end RandomFinitePartitions.Fixed
