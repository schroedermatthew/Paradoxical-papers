import FiniteDeadlines.Lengths
import FiniteDeadlines.OrbitTests
import FiniteDeadlines.Observations
import FiniteDeadlines.Exhaustions
import FiniteDeadlines.Example8
import FiniteDeadlines.Examples
import FiniteDeadlines.Probability
import FiniteDeadlines.Corollary
import FiniteDeadlines.TheoremB
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Audit of §§1–5. A two-point orbit exercises nontrivial
finite index. An initial disagreement tests the floor in equation (10). -/

namespace FiniteDeadlines.Audit
open MeasureTheory MulAction
open scoped Classical
noncomputable section

#print axioms Sample.score_bounds
#print axioms Sample.move
#print axioms Sample.move_M
#print axioms Sample.pick_count
#print axioms Balls.split
#print axioms lemma1
#print axioms lemma2
#print axioms theoremA
#print axioms theoremA_positive
#print axioms theoremA_infinite
#print axioms AsdimB.asdim
#print axioms Net.dimension
#print axioms lemma3_minimal
#print axioms Binary.lemma3_shift
#print axioms generic_dimension
#print axioms theoremB
#print axioms theoremB_minimal
#print axioms Lattice.lower
#print axioms Lattice.upper
#print axioms markers
#print axioms Lattice.patches
#print axioms Lattice.prepare
#print axioms Lattice.borel
#print axioms Lattice.rank
#print axioms Lattice.example4
#print axioms Lattice.example5
#print axioms Lattice.contrast
#print axioms Clockwork.change_le
#print axioms Clockwork.light
#print axioms Clockwork.Plan.free
#print axioms Clockwork.Plan.half
#print axioms Clockwork.Plan.no_selection
#print axioms example8
#print axioms Samples.balls
#print axioms Samples.transfer
#print axioms Samples.countable_zero
#print axioms Samples.bound
#print axioms Samples.cubes_reiter
#print axioms Samples.interval_reiter
#print axioms Samples.direct_reiter
#print axioms Samples.lamp_reiter
#print axioms Samples.opening
#print axioms Lattice.metabelian
#print axioms Lattice.direct_exhaustion
#print axioms Lattice.lamp_exhaustion


#print axioms theoremC_pointwise
#print axioms theoremC_subsequence
#print axioms Data.R_mono
#print axioms Data.advance
#print axioms Data.hyperfinite
#print axioms theoremC_converse
#print axioms theoremC
#print axioms theoremC_list_pointwise
#print axioms Region.Sequence.components
#print axioms Region.Sequence.separate
#print axioms Region.Sequence.dichotomy
#print axioms Samples.proper_balls
#print axioms theoremC_list
#print axioms corollary7
#print axioms Sample.share
#print axioms Sample.collision
#print axioms Sample.coarsen
#print axioms Sample.measurable_scores
#print axioms bounded_exhaustion
#print axioms first_stage
#print axioms fixed_bound
#print axioms fixed_schedule
#print axioms countable_fixed_schedule
#print axioms lemma6
#print axioms capture_schedule
#print axioms theoremC_forward
#print axioms envelope_agrees
#print axioms hyperfinite_of_overlap
#print axioms corollary7_forward
#print axioms increasing_deadlines
#print axioms limit_score
#print axioms waiting_time
#print axioms waiting_reduction

private abbrev G := Equiv.Perm Bool

local instance : MeasurableConstSMul G Bool := ⟨fun _ => measurable_of_countable _⟩

private def F (_ : ℕ) : Setoid Bool := Setoid.ker id

private theorem discrete : Tower G F where
  test _ := measurable_of_countable _
  finite _ _ := Set.toFinite _
  inc _ := fun r => r
  inside := by
    intro i x y (r : x = y)
    exact r ▸ (orbitRel G Bool).refl x

private theorem hf : Hyperfinite G Bool := lemma6 discrete fun _ => Set.toFinite _

example : Hyperfinite G Bool := by
  apply hyperfinite_of_overlap discrete 1 (fun _ _ => Set.univ)
  · exact fun _ _ _ => ⟨0, fun _ _ => Set.mem_univ _⟩
  · intro x
    refine ⟨0, fun n _ => ?_⟩
    apply (Set.encard_image_le _ _).trans
    simp [Set.encard_pair (by decide : false ≠ true)]

private def point : Sample G where
  support := {1}
  weight g := if g = 1 then 1 else 0
  pos := by simp
  outside := by
    intro g hg
    exact ite_eq_right (by simpa using hg)
  total := by simp

example : ∃ t : ℕ → Bool → ℕ, Agrees G t ∧ ∀ x, StrictMono fun n => t n x := by
  obtain ⟨_, t, _, _, _, _, inc, a, _⟩ := theoremC_forward (fun _ => point) hf
  exact ⟨t, a, inc⟩

example : 1 / ((0:ℝ)+1) ≤ point.M (F 0) true ∧ 1 / ((0:ℝ)+1) ≤ point.Q (F 0) true :=
  point.share _ _ 0 (by simp [Sample.cells, point])

example : ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ n, 0 < t n := by
  obtain ⟨_, h, ex, _⟩ := bounded_exhaustion hf
  obtain ⟨t, inc, pos, _⟩ := countable_fixed_schedule h ex (fun _ => point)
    (fun _ => Measure.dirac true)
  exact ⟨t, inc, pos⟩

example : ∃ f : ℕ → Bool → ℕ, (∀ n, Measurable (f n)) ∧ ∀ n x, f n x = 0 := by
  have hit (x) : Captures discrete.limit point.support x := by
    intro g hg
    have e : g = 1 := by simpa [point] using hg
    rw [e, one_smul]
  have ok (x) := (point.full_scores _ _ (hit x)).1.ge
  obtain ⟨f, hm, spec, _⟩ := waiting_reduction discrete (fun _ => point) 1
    (fun x => Filter.Eventually.of_forall fun _ => ok x)
  refine ⟨f, hm, fun n x => Nat.eq_zero_of_le_zero (((spec n x).1 (ok x) _).mpr ?_)⟩
  exact (point.full_scores _ _ (show Captures (F 0) point.support x by
    intro g hg
    have e : g = 1 := by simpa [point] using hg
    rw [e, one_smul])).1.ge

private def spike (n : ℕ) (x : Bool) : ℕ := if n = 0 ∧ x = true then 1 else 0

/-- Without the floor n in (10), the first disagreement can persist forever. -/
example : Agrees G spike ∧ ¬ Agrees G (running spike) := by
  constructor
  · intro x y _
    exact ⟨1, fun n hn => by simp [spike, Nat.ne_of_gt hn]⟩
  · intro a
    have e : orbitRel G Bool true false := ⟨Equiv.swap false true, by simp⟩
    obtain ⟨N, hN⟩ := a e
    have le : 1 ≤ running spike N true := le_running spike (Nat.zero_le N) true
    rw [hN N le_rfl] at le
    have z : running spike N false ≤ 0 := running_le.mpr fun _ _ => by simp [spike]
    exact Nat.not_succ_le_zero _ (le.trans z)

example : ∃ t : ℕ → Bool → ℕ, Agrees G t ∧ ∀ n x, spike n x ≤ t n x := by
  obtain ⟨b, hm, le, a⟩ := corollary7_forward hf spike (fun _ => measurable_of_countable _)
  obtain ⟨t, _, _, good, bound⟩ := increasing_deadlines hm a
  exact ⟨t, good, fun n x => (le n x).trans (bound n x)⟩

-- A single point mass cannot satisfy (1) on the two-element group.
example : ¬ Reiter (fun _ => point) := by
  intro h
  let g : G := Equiv.swap false true
  have ne : g ≠ 1 := fun e => by
    have a := DFunLike.congr_fun e false
    simp [g] at a
  obtain ⟨_,sm⟩ := (h g 1 one_pos).exists
  have bad := sm {1}
  norm_num [Sample.mass,point,smul_eq_mul,ne] at bad

-- An orbit of two points can be partitioned within a single bounded ball.
local instance : Fintype G := Fintype.ofFinite G

private def allBalls : Balls G where
  K _ := Finset.univ
  mono _ _ _ := le_rfl
  one _ := Finset.mem_univ _
  inv _ := Finset.mem_univ _
  mul _ _ := Finset.mem_univ _
  full _ := ⟨0,Finset.mem_univ _⟩

example : DimensionLE allBalls Bool 0 := by
  refine ⟨fun _ => Set.univ,fun _ => ⟨MeasurableSet.univ,?_⟩,fun _ => ⟨0,trivial⟩⟩
  intro r _
  refine ⟨⊤,0,measurable_const,?_,?_⟩
  · intro x y _
    exact ⟨Equiv.swap x.val y.val,Finset.mem_univ _,Equiv.swap_apply_left _ _⟩
  · intro x
    have sub : cell (⊤ : Setoid (Set.univ : Set Bool)) ''
        {y | allBalls.close r x.val y.val} ⊆ {cell ⊤ x} := by
      rintro _ ⟨y,_,rfl⟩
      exact cell_eq (R := ⊤) (x := y) (y := x) trivial
    exact (Set.encard_le_encard sub).trans (by simp)

end
end FiniteDeadlines.Audit

#print axioms FiniteDeadlines.single_orbit
#print axioms FiniteDeadlines.Balls.rho_le
#print axioms FiniteDeadlines.Balls.rho_symm
#print axioms FiniteDeadlines.Balls.rho_tri
#print axioms FiniteDeadlines.Balls.rho_zero
#print axioms FiniteDeadlines.Balls.rho_test
#print axioms FiniteDeadlines.Lattice.example5_full
