import LampDimension.GraphForm
import LampDimension.Quantitative
import LampDimension.AssignmentAudit
import LampDimension.TicketAudit
import LampDimension.LogBound
import LampDimension.Chains
import LampDimension.Copies
import LampDimension.Block
import LampDimension.Layers
import LampDimension.Measures
import LampDimension.Partitions
import LampDimension.Mean

/-! # Boundary cases and axiom checks for Theorems A–D -/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension.Audit
open Bernoulli

/-- At the borderline a nonempty line list works, but the universal
assertion fails. One more available value suffices. -/
theorem borderline :
    LineList 1 4 (1/2) (fun i : Fin 4 => fun x => residue 4 x i) ∧
    ¬ Universal 1 4 (1/2) ∧ Universal 1 5 (1/2) := by
  refine ⟨line_sufficient (by decide) (by norm_num) (by norm_num),?_,?_⟩
  · rw [theoremD (by decide) (by decide) (by norm_num)]
    norm_num
  · rw [theoremD (by decide) (by decide) (by norm_num)]
    norm_num

theorem below :
    ¬ ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m → ℤ → ℤ, LineList 1 3 (1/2) f := by
  rw [theoremD_line (by decide) (by norm_num)]
  norm_num

theorem lost (x : ℤ) :
    (∑ i : Fin 4, (residue 4 x i : ℝ)) / 4 = 3/2 := by
  simpa using (show (∑ i : Fin 4, (residue 4 x i : ℝ)) / (4:ℕ) = 3/2 by
    rw [line_average (by decide)]
    norm_num)

/-- Dropping freeness from Theorem C would make it false. -/
theorem trivial_action :
    (∀ _i : Fin 1, BoundedCell 0 (⊤ : Setoid Unit)) ∧
    (∀ x : Unit, (1-(1/2:ℝ))*Fintype.card (Fin 1) ≤
      number (fun _i : Fin 1 => Holds 1 (⊤ : Setoid Unit) x)) ∧
    ¬ (1/576:ℝ)*(1/(1/2))^2 ≤ 0 := by
  refine ⟨fun _ x y _ => ⟨1,⟨[],by simp,by simp,rfl⟩,Subsingleton.elim _ _⟩,?_,by norm_num⟩
  intro x
  have a : Holds 1 (⊤ : Setoid Unit) x := fun _ _ => trivial
  norm_num [number_sum,a]

/-- Concentrating all mass at the basepoint has radius zero and pays
full variation for a move to a distinct point. -/
def point : Kernel 0 where
  S x := {x}
  w x z := if z = x then 1 else 0
  nonneg _ _ := by split <;> norm_num
  zero _ _ n := ite_eq_right (by simpa using n)
  total _ := by simp
  inside x z e := by
    rw [mem_singleton.mp e,mul_inv_cancel]
    exact ⟨[],by simp,by simp,rfl⟩

theorem cost_of_point (x y : W) (ne : x ≠ y) : point.tv x y = 1 := by
  norm_num [Kernel.tv,point,ne,ne.symm]

open Delays

/-- Two centers on a line tie at the midpoint. A deficit of two from
one endpoint is possible for the winner a single step away. -/
theorem two_centers :
    let d := fun i : Bool => if i then 2 else 0
    let e := fun _i : Bool => 1
    let D := fun _i : Bool => 0
    Wins 1 D e true ∧ true ∈ contenders 1 d D ∧ true ∉ contenders 0 d D := by
  norm_num [Wins,contenders]

theorem two_center_mean :
    (∑' D : (↑(univ : Finset Bool) → ℕ),
      mass 1 D * (contenders 1 (fun i => if i.val then 2 else 0) D).card) ≤ Real.exp 3 := by
  have h := lemma2 (r := 1) (s := 1) le_rfl (β := 1) zero_lt_one
    (fun i : Bool => if i then 2 else 0) univ (by intro i; cases i <;> decide)
  simpa [show (2:ℝ)+1 = 3 by norm_num] using h.2.2.1

/-- At scale one a cover with twelve families and diameter forty
exists. One family is impossible at every finite diameter. -/
theorem scale_one :
    Nonempty (Cover 1 40 W (Strip.Fam 1)) ∧ Fintype.card (Strip.Fam 1) = 12 ∧
    ∀ D : ℝ, IsEmpty (Cover 1 D W (Fin 1)) := by
  obtain ⟨⟨e,n⟩,h⟩ := Strip.ordinary_profile (s := 1) (by decide)
  refine ⟨by simpa [Strip.diameter,Strip.L,Strip.v] using e,n,fun D => ⟨fun c => ?_⟩⟩
  have k := h c
  norm_num at k

end LampDimension.Audit

#print axioms LampDimension.theoremC
#print axioms LampDimension.Kernel.lemma3
#print axioms LampDimension.cover_of_list
#print axioms LampDimension.theoremD
#print axioms LampDimension.theoremD_line
#print axioms LampDimension.line_average

#print axioms LampDimension.Delays.lemma2
#print axioms LampDimension.Delays.forced
#print axioms LampDimension.Delays.ineligible_fraction
#print axioms LampDimension.Delays.excess

#print axioms LampDimension.Local.finite_lemma
#print axioms LampDimension.Local.block
#print axioms LampDimension.Copies.concentration
#print axioms LampDimension.Copies.strict
#print axioms LampDimension.tour
#print axioms LampDimension.cover_iff_color
#print axioms LampDimension.Cube.sperner
#print axioms LampDimension.theoremB_lower
#print axioms LampDimension.Strip.ordinary_profile
#print axioms LampDimension.Audit.scale_one

namespace LampDimension
#print axioms Local.lemma1
#print axioms Local.lemma1_graph
#print axioms Horizontal.blocks
#print axioms Routes.Push.sub
#print axioms Routes.pick_list
#print axioms Routes.parameters
#print axioms theoremA
#print axioms theoremB_upper
#print axioms theoremB

end LampDimension
