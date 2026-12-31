import Paper8.SolenoidFirstAction
import Paper8.RankExamples
import Paper8.ExampleActs

/-! §10.4. The first solenoid action has all the dynamical properties
of the paper. An open set of fixed points would project to an open
set in the base and in each individual solenoid. -/

open Paper8.Plane Paper8.Dyadic
noncomputable section
namespace Paper8.Solenoid

theorem first_free (t : ℝ) (ht : Irrational t) :
    let _ := first t
    ∀ g : First, g ≠ 1 → ∀ O : Set K₁, IsOpen O → O.Nonempty → ∃ y ∈ O, g • y ≠ y := by
  intro _ g ne O ho hn
  by_contra! fixed
  have eq : g.right = 1 := by
    by_contra h
    obtain ⟨x,⟨y,hy,rfl⟩,bad⟩ := Ends.topologically_free _ h _
      (isOpenMap_fst _ ho) (hn.image Prod.fst)
    exact bad (congrArg Prod.fst (fixed _ hy))
  apply ne
  refine SemidirectProduct.ext (Subtype.ext (funext fun i => ?_)) eq
  let U := (fun y : K₁ => y.2 i) '' O
  have hu : IsOpen U := ((isOpenMap_eval i).comp isOpenMap_snd) _ ho
  have he (x : S) (hx : x ∈ U) : lamp t (g.left.val i) x = x := by
    obtain ⟨y,hy,rfl⟩ := hx
    have h := congrArg (fun z : K₁ => z.2 i) (fixed _ hy)
    change lamp t (g.left.val i) (y.2 (g.right⁻¹ * i)) = y.2 i at h
    rwa [eq,inv_one,one_mul] at h
  obtain ⟨hk,ha⟩ := affine_fixed (a := J t (g.left.val i).left.toAdd)
    (k := (g.left.val i).right) hu (hn.image _) he
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective
    (J_inj ht.ne_zero (ha.trans (map_zero _).symm))) hk

theorem first_properties (t : ℝ) (ht : Irrational t) :
    let _ := first t
    Plane.Properties Dyadic.First (Ends.Space × (Plane.Q → S)) := by
  let _ := first t
  let : ContinuousConstSMul First K₁ := first_continuous t
  have m := first_minimal t ht
  obtain ⟨a,n⟩ := first_projection (Y := Q → S) (fun _ _ => rfl)
  refine ⟨inferInstance,m,a,n,first_free t ht,?_⟩
  let : Countable Q := distinct.countable
  let : MetricSpace (ℕ → UnitAddCircle) := TopologicalSpace.metrizableSpaceMetric _
  let : MetricSpace S := inferInstanceAs (MetricSpace {x : ℕ → UnitAddCircle // x ∈ groupS})
  let : BorelSpace S := inferInstanceAs (BorelSpace {x : ℕ → UnitAddCircle // x ∈ groupS})
  let : SecondCountableTopology S := inferInstance
  let : BorelSpace (Q → S) := Pi.borelSpace
  let : MetricSpace K₁ := TopologicalSpace.metrizableSpaceMetric _
  exact first_comparison _ m a n

end Paper8.Solenoid
