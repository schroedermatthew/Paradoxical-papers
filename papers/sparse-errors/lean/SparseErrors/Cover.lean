import SparseErrors.Glue
import SparseErrors.Pull

/-! # §5.2. Restriction to a set covered by countably many saturations -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open MulAction
variable [Countable G] [MeasurableEq X] [MeasurableConstSMul G X]

/-- Assign a point to the first member of the list that meets its orbit.
The assignment is invariant even when A itself is not invariant. -/
theorem OnSet.cover (A : Set X) (D : ℕ → Set X) (md : ∀ i, MeasurableSet (D i))
    (good : ∀ i, OnSet G (D i)) (hits : ∀ x ∈ A, ∃ i, ∃ g : G, g • x ∈ D i) : OnSet G A := by
  let p (i : ℕ) (x : A) := ∃ g : G, g • x.val ∈ D i
  have test (i) : Measurable (p i) := Measurable.exists fun g =>
    (md i).mem.comp ((measurable_const_smul g).comp measurable_subtypeVal)
  have ex (x : A) : ∃ i, p i x := hits _ x.prop
  let c (x : A) := Nat.find (ex x)
  have mc : Measurable c := Measurable.find (p := p) (f := fun i _ => i)
    (fun _ => measurable_const) (fun i => (test i).setOf) ex
  have le (x y : A) (e : y.val ∈ orbit G x.val) : c x ≤ c y := by
    apply Nat.find_min'
    obtain ⟨a,ha⟩ := (show p (c y) y from Nat.find_spec (ex y))
    obtain ⟨b,hb⟩ := mem_orbit_iff.mp e
    exact ⟨a*b,by rwa [mul_smul,hb]⟩
  refine Hyperfinite.glue c mc (fun x y e =>
    Nat.le_antisymm (le x y e) (le y x ((orbitRel G X).symm e))) ?_
  intro i
  have m : Measurable (fun x : {z : A // c z = i} => x.val.val) :=
    measurable_subtypeVal.comp measurable_subtypeVal
  let : MeasurableEq {z : A // c z = i} := by
    constructor
    have e : diagonal {z : A // c z = i} =
        {p : {z : A // c z = i} × {z : A // c z = i} | p.1.val.val = p.2.val.val} := by
      ext p
      exact ⟨fun h => congrArg (fun x : {z : A // c z = i} => x.val.val) h,
        fun h => Subtype.ext (Subtype.ext h)⟩
    rw [e]
    exact measurableSet_eq_fun (m.comp measurable_fst) (m.comp measurable_snd)
  refine (good i).pull (md i) (fun x : {z : A // c z = i} => x.val.val)
    (measurable_subtypeVal.comp measurable_subtypeVal)
    (fun _ _ e => Subtype.ext (Subtype.ext e)) ?_
  intro x
  have h : p (c x.val) x.val := Nat.find_spec (ex x.val)
  rw [x.prop] at h
  exact h

end SparseErrors
