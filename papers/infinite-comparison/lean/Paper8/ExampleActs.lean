import Paper8.ExampleWalk
import Paper8.ExampleEndsMeasure
import Paper8.Comparison

/-! The three rotation actions of §§10.1 and 11, including topological
amenability of the full groups. The affine quotient is handled by two
successive applications of the section argument. -/

open SemidirectProduct Paper8.Sample Paper8.Rotate
noncomputable section
namespace Paper8.Plane

theorem linear_faith (q : Q) (h : ∀ v : V, q • v = v) : q = 1 := by
  apply Subtype.ext
  exact Multiplicative.toAdd.injective (AddEquiv.ext h)

theorem affine_faith (a : Aff) (h : ∀ v : V, a • v = v) : a = 1 := by
  have hz : a.left.toAdd = 0 := by
    have e := h 0
    change a.left.toAdd + a.right.val.toAdd 0 = 0 at e
    rwa [map_zero,add_zero] at e
  apply SemidirectProduct.ext hz
  apply linear_faith
  intro v
  have e := h v
  change a.left.toAdd + a.right.val.toAdd v = v at e
  rw [hz,zero_add] at e
  exact e

local instance : MulAction Aff Ends.Space := MulAction.compHom _ (rightHom : Aff →* Q)

theorem good_affine : Good Aff Ends.Space :=
  Ends.good.semidirect (Approx.comm (Multiplicative V)) linear id continuous_id (fun _ _ => rfl)

theorem good_full (θ : Rotate.Circle) :
    let _ := fullAction Ends.Space θ
    Good Γ₀ (Ends.Space × (V → Rotate.Circle)) := by
  let _ := fullAction Ends.Space θ
  exact good_affine.semidirect (Approx.comm (lamps Z V)) (lampShift Z Aff V) Prod.fst continuous_fst
    (fun _ _ => rfl)

theorem good_small (θ : Rotate.Circle) (I : Type) [MulAction Q I] :
    let _ := action Ends.Space I θ (MonoidHom.id Q)
    Good (Wreath Z Q I) (Ends.Space × (I → Rotate.Circle)) := by
  let _ := action Ends.Space I θ (MonoidHom.id Q)
  exact Ends.good.semidirect (Approx.comm (lamps Z I)) (lampShift Z Q I) Prod.fst continuous_fst
    (fun _ _ => rfl)

abbrev K (I : Type) := Ends.Space × (I → Rotate.Circle)

def Properties (G Y : Type) [Group G] [TopologicalSpace Y] [MeasurableSpace Y] [MulAction G Y] :
    Prop :=
  ContinuousConstSMul G Y ∧ MulAction.IsMinimal G Y ∧ TopologicallyAmenable G Y ∧
  NoInvariantProbability G Y ∧
  (∀ g : G, g ≠ 1 → ∀ O : Set Y, IsOpen O → O.Nonempty → ∃ y ∈ O, g • y ≠ y) ∧
  (∀ O : Set Y, IsOpen O → O.Nonempty → Compares G O)

theorem small_properties (I : Type) [Countable I] [MulAction Q I]
    (faith : ∀ q : Q, (∀ i : I, q • i = i) → q = 1) (t : ℝ) (ht : Irrational t) :
    let _ := action Ends.Space I (t : Rotate.Circle) (MonoidHom.id Q)
    Properties (Wreath Z Q I) (K I) := by
  let θ : Rotate.Circle := t
  let ρ := MonoidHom.id Q
  let _ := action Ends.Space I θ ρ
  let : ContinuousConstSMul (Wreath Z Q I) (K I) := Rotate.continuous θ ρ
  have ht' := Rotate.dense t ht
  have m := Rotate.minimal (I := I) θ ht' ρ Function.surjective_id Ends.minimal
  have a := (good_small θ I).amenable
  have h := Rotate.no_invariant (I := I) θ ρ Function.surjective_id Ends.no_invariant
  refine ⟨inferInstance,m,a,h,Rotate.topologically_free θ ht' ρ faith,?_⟩
  let : Infinite Q := Infinite.of_injective _ shear_injective
  let : Countable Q := distinct.countable
  let : Countable Z := inferInstanceAs (Countable ℤ)
  let : MetricSpace (K I) := TopologicalSpace.metrizableSpaceMetric _
  exact theoremA_c_all_orbits Z I ⟨2,by decide,matrix_towers⟩ _ m a h

theorem full_properties (t : ℝ) (ht : Irrational t) :
    let _ := fullAction Ends.Space (t : Rotate.Circle)
    Properties Γ₀ (K V) := by
  let θ : Rotate.Circle := t
  let ρ := (rightHom : Aff →* Q)
  let _ := fullAction Ends.Space θ
  let : ContinuousConstSMul Γ₀ (K V) := Rotate.continuous θ ρ
  have ht' := Rotate.dense t ht
  have m := Rotate.minimal (I := V) θ ht' ρ rightHom_surjective Ends.minimal
  have a := (good_full θ).amenable
  have h := Rotate.no_invariant (I := V) θ ρ rightHom_surjective Ends.no_invariant
  refine ⟨inferInstance,m,a,h,Rotate.topologically_free θ ht' ρ affine_faith,?_⟩
  let : MetricSpace (K V) := TopologicalSpace.metrizableSpaceMetric _
  let : Infinite (K V) := h.infinite
  let : Infinite Q := Infinite.of_injective _ shear_injective
  have onto : Function.Surjective π₀ := rightHom_surjective.comp (Wreath.onto Z Aff V)
  intro O ho hn
  exact comparison_of_single π₀ onto m (fun _ => multiplicity_one θ ht' Ends.minimal)
    a (by decide : 0 < 2) matrix_towers ho hn

end Paper8.Plane
