import AmenableToasts.Actions
import Mathlib.Topology.UnitInterval

/-! # Shift graphs of amenable groups

Weilacher asks in his thesis (Question 3.1.18) whether the shift graph of every amenable group is
hyperfinite, whether it is toastable, and whether its asymptotic separation index is finite or even
at most one. The answer to all parts is yes. RayjunWang was the first to prove the hyperfiniteness.
Here it follows from the toast. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Amenable)

section Shift
variable (A G : Type*) [Group G]
attribute [local instance] arrowAction

/-- The points of the shift space `A^G` with trivial stabilizer. -/
def FreePart : SubMulAction G (G → A) where
  carrier := {x | ∀ g : G, g • x = x → g = 1}
  smul_mem' h x hx g e := by
    have k : (h⁻¹*g*h) • x = x := by rw [mul_smul,mul_smul,e,inv_smul_smul]
    have := hx _ k
    rw [mul_assoc,inv_mul_eq_one] at this
    exact right_eq_mul.mp this

theorem FreePart.free (g : G) (x : FreePart A G) (h : g • x = x) : g = 1 :=
  x.property g (congrArg Subtype.val h)

variable [MeasurableSpace A]

theorem shift_measurable (g : G) : Measurable fun x : G → A => g • x :=
  Measurable.of_eval fun a => measurable_pi_apply (g⁻¹ • a)

theorem free_measurable (g : G) : Measurable fun x : FreePart A G => g • x :=
  ((shift_measurable A G g).comp measurable_subtypeVal).subtype_mk

instance [Countable G] [StandardBorelSpace A] : StandardBorelSpace (FreePart A G) := by
  have m : MeasurableSet {x : G → A | ∀ g : G, g • x = x → g = 1} := by
    have e : {x : G → A | ∀ g : G, g • x = x → g = 1} =
        ⋂ g : G, {x | g • x = x → g = 1} := by ext x; simp
    rw [e]
    refine MeasurableSet.iInter fun g => ?_
    by_cases h : g = 1
    · simp [h]
    · simp only [h,imp_false]
      exact (measurableSet_eq_fun (shift_measurable A G g) measurable_id).compl
  exact m.standardBorel

/-- A point with different values at different group elements has trivial stabilizer. -/
instance [Countable G] [Infinite A] : Nonempty (FreePart A G) := by
  obtain ⟨f,hf⟩ := exists_injective_nat G
  let x : G → A := fun g => Infinite.natEmbedding A (f g)
  have inj : Function.Injective x := (Infinite.natEmbedding A).injective.comp hf
  refine ⟨⟨x,fun g e => ?_⟩⟩
  have : g⁻¹ • (1 : G) = 1 := inj (congrFun e 1)
  rwa [smul_eq_mul,mul_one,inv_eq_one] at this

/-- **The shift graph**, Section 3.1.3 of the thesis. This is the Schreier graph of the set `S` for
the shift on the points of `[0,1]^G` with trivial stabilizer. -/
def shiftGraph {G : Type*} [Group G] (S : Finset G) : SimpleGraph (FreePart unitInterval G) :=
  schreier (FreePart unitInterval G) (S : Set G)

end Shift

/-- **Corollary 4 (b).** Let `G` be a countable amenable group, and let `S` be a finite set of group
elements. Then the shift graph is hyperfinite and toastable, and its asymptotic separation index is
at most one. If `G` is infinite and `S` generates it, then the index is equal to one. -/
theorem corollary4_b {G : Type*} [Group G] [Countable G] (ha : Amenable G) (S : Finset G) :
    HyperfiniteGraph (shiftGraph S) ∧ Toastable (shiftGraph S) ∧ asi (shiftGraph S) ≤ 1 ∧
      (Infinite G → Subgroup.closure (S : Set G) = ⊤ → asi (shiftGraph S) = 1) := by
  have hm := free_measurable unitInterval G
  obtain ⟨a,b,c,d⟩ := theorem2 hm (uniformly_amenable hm ha) (schreier_borel hm S)
    (schreier_edges S)
  refine ⟨a,b,c,fun _ gen => d ?_⟩
  have : Infinite unitInterval := Set.Icc.infinite zero_lt_one
  exact infinite_component (FreePart.free unitInterval G) gen (Classical.arbitrary _)

end AmenableToasts
