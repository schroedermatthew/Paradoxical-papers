import Paper5.FigureCheck
import Paper5.PrintedParameters
import Paper5.PrintedRemarks
import Paper5.BorelTransport
import Paper5.ChargeAverages
import Paper5.PrintedResults
import Paper5.CycleOrbit
import Paper5.Deletion
import Paper5.DoublingExamples
import Paper5.GeneratorExpansion
import Paper5.GroveDetails
import Paper5.AraExel
import Paper5.MainResults
import Paper5.FullProduct
import Paper5.CyclePattern
import Paper5.BoundaryEstimate
import Paper5.GroveEnds
import Paper5.GroveConverse
import Paper5.AlgebraCounts
import Paper5.CopyCounts
import Paper5.TorsionExample
import Paper5.Examples
import Paper5.ChargeTorsion
import Paper5.BoundaryExample
import Paper5.ChargeVariation
import Paper5.SubgroupMinimal

/-! # Numbered statements and concrete checks for Paper 5

The aliases retain all parameters of the individual statements.
The separate command-line audit replays the entire import closure.
-/
namespace Paper5

alias lemma3a := lemma3a_printed
alias lemma3b := lemma3b_printed
alias lemma12a := Coloring.exists_equivariant
alias lemma12b := Coloring.separated_sets
alias proposition13 := Insert.minimal_extension
alias proposition13_exact := Insert.minimal_extension_exact
alias lemma14a := Cayley.good_superset
alias lemma14b := Cayley.enlarge_good

open scoped Grove
attribute [local instance] FullProduct.digitTopology FullProduct.digitDiscrete
  FullProduct.subgroupAction FullProduct.subgroupCont

-- The period on the full product cannot equal the one on its closed subsystem.
example : period FullProduct.G (FullProduct.Ω × FullProduct.Y) ≠ 1 := by
  rw [FullProduct.full]
  decide

-- The period obstruction at rank four really excludes doubling.
example : ¬ Equidecomp (FreeGroup (Fin 4)) (Paper4.ends (Fin 4)) 1 2 :=
  Boundary.rank_four.2.2.2.1

section
open Paper5.Arrows
open scoped Classical

-- The zero-labelled edges of Figure 3 exchange the two vertices.
private def flipEdge (x : Bool) (_ : Bool) (_ : Unit) := !x

example (q : Bool → Bool) :
    patternWeight q (moment flipEdge) [false, true] ∅ =
      match q false, q true with
      | false, false => 0
      | true, true => -1
      | _, _ => 1 := by
  let cycle := @List.toFinset Bool (fun a b => Classical.propDecidable (a = b)) [false, true]
  have hc : ¬Clear flipEdge cycle := by
    intro h
    apply h _ (Finset.Subset.refl _) (by simp [cycle])
    intro x _
    exact ⟨(), by cases x <;> simp [cycle, flipEdge]⟩
  have hm : ∀ s, s ⊂ cycle → Clear flipEdge s := by
    intro s hs t ht hn h
    obtain ⟨x,hx⟩ := hn
    obtain ⟨u,hu⟩ := h x hx
    apply hs.2
    intro y _
    apply ht
    change (!x) ∈ t at hu
    cases x <;> cases y <;> first | exact hx | exact hu
  rw [cycle_pattern flipEdge q _ (by simp) hc hm]
  cases h₀ : q false <;> cases h₁ : q true <;>
    norm_num [Zeros, h₀, h₁]

end

section
open Paper5.Cayley
open scoped Classical

-- An involution checks the signs in (36) and the exclusion of edges into holes.
private def exFlow (x _ : ℤˣ) : ℤ := if x = 1 then 2 else -2
example : Valid {-1} 3 exFlow := by
  intro x s hs
  have h : s = -1 := Finset.mem_singleton.mp hs
  subst s
  rcases Int.units_eq_one_or x with rfl | rfl <;> norm_num [exFlow]
example : residualCapacity {-1} 3 ∅ exFlow {1} = 1 ∧
    residualCapacity {-1} 3 ∅ (-exFlow) {1} = 5 ∧
    residualCapacity {-1} 3 {-1} exFlow {1} = 0 := by
  have b : arcs {-1} {1} ({1} : Set ℤˣ)ᶜ = {(1, -1)} := by
    ext ⟨x, s⟩
    simp only [mem_arcs, Set.mem_compl_iff, Finset.mem_singleton, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · exact fun h => h.1
    · rintro ⟨rfl, rfl⟩
      norm_num
  norm_num [residualCapacity, b, exFlow]
end

/-- §1.4. If the class of one maps to the unit and the unit has
order k−1, the class has infinite order or positive order divisible by k−1.
The map and the computation of the target order are the literature inputs. -/
theorem order_of_unit_image {H K : Type*} [AddCommGroup H] [AddCommGroup K]
    (f : H →+ K) (x : H) (e : K) {k : ℕ} (h : f x = e) (he : addOrderOf e = k - 1) :
    addOrderOf x = 0 ∨ (0 < addOrderOf x ∧ k - 1 ∣ addOrderOf x) := by
  rcases Nat.eq_zero_or_pos (addOrderOf x) with hz | hp
  · exact Or.inl hz
  · exact Or.inr ⟨hp, by rw [← he, ← h]; exact addOrderOf_map_dvd f x⟩

example : addOrderOf (1 : ZMod 3) = 0 ∨
    (0 < addOrderOf (1 : ZMod 3) ∧ 3 ∣ addOrderOf (1 : ZMod 3)) :=
  order_of_unit_image (k := 4) (AddMonoidHom.id _) 1 1 rfl (by simp)

/-- §3.3, following Proposition 2. Apply A(c) to the pair 1, 1+k,
then A(a) to an invariant probability and finally A(d). -/
theorem threshold_obstructions {Γ X : Type} [Group Γ] [TopologicalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [CompactSpace X] [T2Space X]
    [ZeroDimensionalSpace X] {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k)
    (hp : period Γ X = k)
    (spectrum : ∀ i j : ℕ, i ≠ j → (Equidecomp Γ X i j ↔
      q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i)) :
    ¬ TwoCopies Γ X ∧ ¬ HasInvariantProbability Γ X ∧ ¬ TopologicallyAmenable Γ X := by
  have noTwo : ¬ TwoCopies Γ X := by
    intro two
    have e := ((theoremA_c two).1 1 (1+k) le_rfl (by omega)).mpr (by simp [hp])
    have := ((spectrum 1 (1+k) (by omega)).mp e).1
    omega
  have noProb : ¬ HasInvariantProbability Γ X := by
    intro prob
    obtain ⟨μ,_⟩ := prob.positiveCharge
    have zero : period Γ X = 0 := (theoremA_a (Γ := Γ) (X := X)).1.mpr ⟨μ⟩
    omega
  exact ⟨noTwo,noProb,fun amen => noTwo (theoremA_d amen noProb)⟩

example :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (X : Type) (_ : TopologicalSpace X)
      (_ : Nonempty X) (_ : CompactSpace X) (_ : TopologicalSpace.MetrizableSpace X)
      (_ : ZeroDimensionalSpace X) (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
      period Γ X = 1 ∧ ¬ TwoCopies Γ X ∧ ¬ HasInvariantProbability Γ X ∧
      ¬ TopologicallyAmenable Γ X := by
  obtain ⟨G,g,c,X,t,n,b,m,z,a,s,p,h⟩ := AE.proposition2 (q := 2) (k := 1) (by decide) (by decide)
  exact ⟨G,g,c,X,t,n,b,m,z,a,s,p,threshold_obstructions le_rfl (by decide) p h⟩

-- §3.3. Test both sides of the threshold and both signs of the difference.
example : Equidecomp (FreeGroup (Fin 2)) (Paper4.ends (Fin 2)) 1 2 :=
  ((Boundary.proposition2_one (k := 1) (by decide)).2 1 2 (by decide)).mpr (by decide)
example : ¬Equidecomp (FreeGroup (Fin 2)) (Paper4.ends (Fin 2)) 0 1 :=
  fun h => Nat.not_succ_le_zero 0
    (((Boundary.proposition2_one (k := 1) (by decide)).2 0 1 (by decide)).mp h).1

section
open AEMonoid
example : (5:ℕ) • u 2 3 = (2:ℕ) • u 2 3 :=
  (pattern 2 3 5 2 (by decide)).mpr (by decide)
example : (1:ℕ) • u 2 3 ≠ (4:ℕ) • u 2 3 :=
  fun h => (by decide : ¬ (2 ≤ 1 ∧ 2 ≤ 4 ∧ (3:ℤ) ∣ 4 - 1))
    ((pattern 2 3 1 4 (by decide)).mp h)
example : (2:ℕ) • u 2 3 ≠ (4:ℕ) • u 2 3 :=
  fun h => (by decide : ¬ (2 ≤ 2 ∧ 2 ≤ 4 ∧ (3:ℤ) ∣ 4 - 2))
    ((pattern 2 3 2 4 (by decide)).mp h)

-- One clopen set in a single action gives all three tests at once.
example :
    ∃ (_ : MulAction (FreeGroup (AE.Letters 2 3)) (ℕ → Bool))
      (_ : ContinuousConstSMul (FreeGroup (AE.Letters 2 3)) (ℕ → Bool))
      (A : Set (ℕ → Bool)), IsClopen A ∧ A.Nonempty ∧
      Moves (FreeGroup (AE.Letters 2 3)) (stack A 2) (stack A 5) ∧
      ¬ Moves (FreeGroup (AE.Letters 2 3)) (stack A 1) (stack A 4) ∧
      ¬ Moves (FreeGroup (AE.Letters 2 3)) (stack A 2) (stack A 4) := by
  obtain ⟨a,c,A,ha,ne,h⟩ := AE.clopen_generator (q := 2) (k := 3) (by decide) (by decide)
  refine ⟨a,c,A,ha,ne,(h _ _).mpr (relation 2 3),?_,?_⟩
  · rw [h,pattern 2 3 1 4 (by decide)]
    decide
  · rw [h,pattern 2 3 2 4 (by decide)]
    decide
end

-- §§1–3. Rank two gives the zero ring. At rank four a single copy
-- changes to seven but cannot double. At threshold three and period two
-- test both signs of the difference and both obstructions to doubling.
example : Nonempty (ClopenCharge (FreeGroup (Fin 2)) (Paper4.ends (Fin 2)) (ZMod 1)) := by
  rw [← show Fintype.card (Fin 2) - 1 = 1 by decide]
  exact (Printed.lemma1 (Fin 2) (by decide)).2

example : Equidecomp (FreeGroup (Fin 4)) (Paper4.ends (Fin 4)) 1 7 ∧
    ¬ Equidecomp (FreeGroup (Fin 4)) (Paper4.ends (Fin 4)) 1 2 :=
  ⟨Boundary.rank_four.2.2.1,Boundary.rank_four.2.2.2.1⟩

example : ∃ (_ : MulAction (FreeGroup ℕ) (ℕ → Bool))
    (_ : ContinuousConstSMul (FreeGroup ℕ) (ℕ → Bool)),
    period (FreeGroup ℕ) (ℕ → Bool) = 2 ∧
    ¬ Equidecomp (FreeGroup ℕ) (ℕ → Bool) 2 4 ∧
    Equidecomp (FreeGroup ℕ) (ℕ → Bool) 4 8 ∧
    ¬ Equidecomp (FreeGroup ℕ) (ℕ → Bool) 3 6 ∧
    Equidecomp (FreeGroup ℕ) (ℕ → Bool) 5 3 := by
  obtain ⟨a,c,p,e⟩ := Model.proposition2 (q:=3) (k:=2) (by decide) (by decide)
  refine ⟨a,c,p,?_,?_,?_,?_⟩
  · rw [e 2 4 (by decide)]; decide
  · rw [e 4 8 (by decide)]; decide
  · rw [e 3 6 (by decide)]; decide
  · rw [e 5 3 (by decide)]; decide

-- §10. At the empty set of neighbors every center is selected.
example {Γ : Type} [Group Γ] [Countable Γ] [Infinite Γ] :
    ∃ N : Coloring (∅ : Finset Γ) → Set Γ, ∀ c, N c = Set.univ := by
  obtain ⟨N,_,_,_,cover,_⟩ := (Printed.lemma12 (S := (∅ : Finset Γ)) (by simp) (by simp)).2
  refine ⟨N,fun c => Set.eq_univ_of_forall fun x => ?_⟩
  obtain ⟨s,hs,h⟩ := cover c x
  have : s = 1 := by simpa using hs
  simpa [this] using h

#print axioms theoremA_a
#print axioms theoremA_b
#print axioms infinite_iff_equal
#print axioms first_doubling
#print axioms theoremA_c
#print axioms theoremA_d
#print axioms theoremB
#print axioms theoremC
#print axioms theoremD
#print axioms lemma1a
#print axioms lemma1b
#print axioms Boundary.equation6
#print axioms Boundary.rank_four
#print axioms order_of_unit_image
#print axioms threshold_obstructions
#print axioms Model.proposition2
#print axioms Boundary.proposition2_one
#print axioms AEMonoid.fg
#print axioms AEMonoid.conical
#print axioms AEMonoid.finite
#print axioms AEMonoid.cyclic
#print axioms AEMonoid.pattern
#print axioms AEMonoid.presented
#print axioms AEMonoid.descend
#print axioms AE.rank
#print axioms AE.clopen_generator
#print axioms AE.mem_fullGroup_iff
#print axioms AE.countable_fullGroup
#print axioms AE.infinite_orbit
#print axioms AE.local_extension
#print axioms AE.Rearranges.change
#print axioms AE.transfer
#print axioms AE.from_representative
#print axioms AE.proposition2
#print axioms figure_one
#print axioms lemma3a
#print axioms lemma3b
#print axioms lemma4
#print axioms proposition5
#print axioms proposition6
#print axioms proposition6_exact
#print axioms lemma7
#print axioms proposition8
#print axioms Cayley.boundary_estimate
#print axioms Cayley.closed_cuts_of_estimate
#print axioms Arrows.cycle_pattern
#print axioms Arrows.proposition9
#print axioms lemma10
#print axioms lemma11
#print axioms lemma12a
#print axioms lemma12b
#print axioms proposition13
#print axioms proposition13_exact
#print axioms lemma14a
#print axioms lemma14b
#print axioms Cayley.lemma14c
#print axioms proposition15
#print axioms Cayley.lemma16
#print axioms SetSystem.classification
#print axioms Grove.Family.lemma7_converse
#print axioms Grove.Family.Balanced.realize
#print axioms Grove.Family.Balanced.ends
#print axioms FullProduct.example75
#print axioms FixedGrove.binary_one
#print axioms Exterior.binary_subshift
#print axioms Arrows.uniform_pair
#print axioms Arrows.Family.upper_subgroup
#print axioms Arrows.build_supported
#print axioms Reduction.initial_fixed
#print axioms Reduction.common_graph
#print axioms Reduction.Holes.retract
#print axioms Reduction.Short.crosses
#print axioms TorsionExample.period_two
#print axioms borel_copyCounts
#print axioms minimal_copyCounts

-- Supporting arguments.
#print axioms theoremB_common_action
#print axioms exact_remainder
#print axioms Boundary.finite_disagreement
#print axioms Boundary.integral_atom
#print axioms Boundary.integral_finite_change
#print axioms ProductCharge.partition_exists
#print axioms ProductCharge.Partitions.common
#print axioms ProductCharge.Partitions.independent
#print axioms Charge.product_box
#print axioms Charge.product_grid
#print axioms Charge.product_invariant
#print axioms Flow.no_clopen_probability
#print axioms Grove.Family.rank_smul
#print axioms Grove.Family.mem_coordinates_iff
#print axioms Grove.Family.coordinates_closedEmbedding
#print axioms Grove.Family.coordinates_smul
#print axioms Grove.Family.PathDefect.finite_change_total
#print axioms Grove.Family.splitHomeomorph_symm_smul
#print axioms Printed.lemma7
#print axioms Printed.proposition8
#print axioms TorsionFactor.stabilizer
#print axioms TorsionFactor.singleton
#print axioms TorsionFactor.charge
#print axioms Arrows.critical_cycle_iff
#print axioms Arrows.Cycle.pattern
#print axioms Arrows.build_with_charge
#print axioms Scale.conclusions.doubling_examples
#print axioms Coloring.least_spare
#print axioms Cayley.generator_expansion
#print axioms Cayley.partition_estimate
#print axioms Exterior.selected_overlap
#print axioms Exterior.Family.common_choices
#print axioms Reduction.Shapes.fill_finite
#print axioms Reduction.Deletion.edge_iff
#print axioms Reduction.Deletion.vertex_iff
#print axioms Reduction.Expands.right_four
#print axioms Reduction.Ambient.right_four
#print axioms Cayley.Routed.erase_loops
#print axioms Cayley.Routed.Simple.route
#print axioms Reduction.contract_cuts

#print axioms Printed.theoremA_b
#print axioms Printed.theoremA
#print axioms Printed.lemma1
#print axioms Printed.pairwise_borel
#print axioms Printed.lemma12
#print axioms Printed.onto_minimal
#print axioms Printed.proposition13_onto
#print axioms Printed.proposition13
#print axioms ProductCharge.sum_sides
#print axioms ProductCharge.Box.refine
#print axioms ProductCharge.Partitions.row
#print axioms ProductCharge.grid_sum
#print axioms ProductCharge.grid_add
#print axioms ProductCharge.extend_eq_grid
#print axioms Charge.pair_product
#print axioms Charge.withIntegerFactor_product
#print axioms Exterior.Basis.induced_edges
#print axioms Exterior.Basis.count_edges
#print axioms Exterior.Basis.expansion
#print axioms Reduction.Shapes.Placed.admissible
#print axioms Reduction.Shapes.Family.decode_marks
#print axioms Reduction.Shapes.Family.to_marked_stage
#print axioms Reduction.Shapes.Family.to_stage
#print axioms Reduction.NoFree.oneEnd_of_expands
#print axioms Reduction.NoFree.oneEnd_subgroup
#print axioms Reduction.dichotomy
#print axioms Cayley.all_reached

#print axioms period_of_spectrum
#print axioms FigureCheck.two_weights
#print axioms FigureCheck.allowed_pair
#print axioms Printed.labeled_traces
#print axioms Printed.proposition6_both
#print axioms Printed.lemma14a
#print axioms Printed.lemma14b
#print axioms Printed.lemma14c
#print axioms Printed.lemma16
#print axioms Printed.proposition2
#print axioms Printed.amenable_subsystem
#print axioms Printed.rearrangement

end Paper5
