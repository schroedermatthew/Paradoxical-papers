import Paper7.CrossedProduct
import Paper7.DenseClopen
import Paper7.Euclidean
import Paper7.ExchangeMeasurable
import Paper7.ExchangeThree
import Paper7.FreeIndependent
import Paper7.IntegerObstruction
import Paper7.InteriorBalance
import Paper7.LayerPrefix
import Paper7.MeetingPhysical
import Paper7.MixedInterior
import Paper7.PairForest
import Paper7.PairVisitIndex
import Paper7.ProfileWalks
import Paper7.RadiusCorollaries
import Paper7.RankJump
import Paper7.RecurrentAllowance
import Paper7.RecurrentEntries
import Paper7.RecurrentNotice
import Paper7.RecurrentObstructions
import Paper7.RecurrentPassages
import Paper7.RecurrentStage
import Paper7.ScoreExamples
import Paper7.Slutsky
import Paper7.SmallGroupTypes
import Paper7.ThresholdValue
import Paper7.BinaryWords
import Paper7.Capped
import Paper7.CappedSpectrum
import Paper7.ExchangePhysical
import Paper7.Geodesic
import Paper7.LayerProbabilityCounts
import Paper7.NoSection
import Paper7.Opposite
import Paper7.OppositeCount
import Paper7.Proposition6
import Paper7.Recurrent
import Paper7.RecurrentBase
import Paper7.RecurrentBoundary
import Paper7.RecurrentBudget
import Paper7.RecurrentCancellation
import Paper7.RecurrentClopen
import Paper7.RecurrentConsequences
import Paper7.RecurrentConsequencesCopies
import Paper7.RecurrentConsequencesDensity
import Paper7.RecurrentConsequencesSpectrum
import Paper7.RecurrentCorrection
import Paper7.RecurrentCut
import Paper7.RecurrentCycle
import Paper7.RecurrentDevelop
import Paper7.RecurrentDirection
import Paper7.RecurrentDispatch
import Paper7.RecurrentExtend
import Paper7.RecurrentExterior
import Paper7.RecurrentExteriorBoard
import Paper7.RecurrentExteriorLegal
import Paper7.RecurrentExteriorPlay
import Paper7.RecurrentFamily
import Paper7.RecurrentFill
import Paper7.RecurrentFlow
import Paper7.RecurrentFlowBounds
import Paper7.RecurrentFree
import Paper7.RecurrentFull
import Paper7.RecurrentGame
import Paper7.RecurrentGameBase
import Paper7.RecurrentGameLegal
import Paper7.RecurrentGamePay
import Paper7.RecurrentGameReply
import Paper7.RecurrentGameValue
import Paper7.RecurrentGrow
import Paper7.RecurrentGuard
import Paper7.RecurrentHeight
import Paper7.RecurrentInequality
import Paper7.RecurrentInterior
import Paper7.RecurrentLevels
import Paper7.RecurrentOrbit
import Paper7.RecurrentPatch
import Paper7.RecurrentPatchCost
import Paper7.RecurrentPatchOld
import Paper7.RecurrentPatchReserve
import Paper7.RecurrentPatchSum
import Paper7.RecurrentPattern
import Paper7.RecurrentPrescribe
import Paper7.RecurrentRanks
import Paper7.RecurrentRay
import Paper7.RecurrentSchedule
import Paper7.RecurrentSingle
import Paper7.RecurrentSingles
import Paper7.RecurrentSinglesBase
import Paper7.RecurrentSinglesRaw
import Paper7.RecurrentSinglesSum
import Paper7.RecurrentTargetHeight
import Paper7.RecurrentTile
import Paper7.RecurrentTiming
import Paper7.RecurrentZero
import Paper7.ShortRadius
import Paper7.StoneComparison
import Paper7.TheoremA
import Paper7.TheoremB
import Paper7.TheoremC
import Paper7.TypeObstruction
import Paper7.Proposition1
import Paper7.StoneFinite
import Paper7.Covered
import Paper7.FineCutDecorRealize
import Paper7.Proposition4
import Paper7.OrdinaryMatchings
import Paper7.CutExample
import Paper7.Proposition3
import Paper7.BranchPlaySection
import Paper7.TreeResidual
import Paper7.ArrayForest
import Paper7.UnitRay
import Paper7.DistanceRecords
import Paper7.GrowthTransfer
import Paper7.NetworkBoundary
import Paper7.ImageCategory
import Paper7.VariableExample
import Paper7.ComeagerExample
import Paper7.ExceptionalTheorem
import Paper7.PatchTheorem
import Paper7.UniversalTrees
import Paper7.CutoffColors
import Paper7.FreeThreshold
import Paper7.OrderExample
import Paper7.OrderSharp
import Paper7.OrderLimits
import Paper7.OrderDyadic
import Paper7.AutoExamples
import Paper7.AutoRayExamples
import Paper7.Examples
import Paper7.Initial
import Paper7.SurplusFinite
import Paper7.RelativeDoubling
import Paper7.GreedyIndependent
import Paper7.TypedInterior
import Paper7.Theorem2Full
import Paper7.Lemma5Full
import Paper7.SuffixLifts
import Paper7.PrintedExamples

/-! # Paper 7. Concrete tests and dependencies of the main proofs -/

open Paper7 Paper7.Flow Paper7.Pairing

namespace Paper7.Audit

example : ∃ M : (⊤ : SimpleGraph Bool).Subgraph, M.IsPerfectMatching ∧
    ∀ x y, M.Adj x y ↔ (!x) = y := by
  apply matching_subgraph (fun b => !b)
  · intro b
    cases b <;> rfl
  · intro b
    cases b <;> simp

example : dart ![0,2,1] (position ![0,2,1] 1 1) = some (1,1) :=
  dart_position (by decide)

example : dart ![0,2,1] 3 = none := dart_none.mpr (by decide)

example : ∃ (g : Bool → ℤ ≃ ℤ) (a : ℤ → Bool) (r : ℤ → ℕ),
    (∀ x, r x < r (parent g a x)) ∧
      Function.Involutive (fun x => eval g (route g a (oddChildren g a) x) x) := by
  let g : Bool → ℤ ≃ ℤ := fun i => Equiv.addRight (if i then 1 else -1)
  let a := fun x : ℤ => decide (0 ≤ x)
  have h : ∀ x, x.natAbs < (parent g a x).natAbs := by
    intro x
    simp [parent, a, g]
    split <;> omega
  exact ⟨g, a, Int.natAbs, h, (pairing g a Int.natAbs h).1⟩

/- Apply the graph-theoretic formulation to the nonempty array action at n = 2. -/
open Paper7.Arrays.Example in
example :
    letI : MeasurableSpace (T 2) := borel (T 2)
    ∃ S : Finset (Γ 2), ∃ w : T 2 → Word S, SquareMatching S w := by
  let : MeasurableSpace (T 2) := borel (T 2)
  let : BorelSpace (T 2) := ⟨rfl⟩
  let : Nonempty (T 2) := nonempty 2 (by decide)
  classical
  let S := Finset.univ.image (Paper7.Arrays.Example.step 2)
  have mem (i) : Paper7.Arrays.Example.step 2 i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨S,theoremB_a_finset (array_no_probability 2) S ?_ ?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    rw [inv_eq_of_mul_eq_one_left (step_mul_self 2 i)]
    exact mem _
  · apply top_unique
    intro g _
    obtain ⟨l,rfl⟩ := step_generates 2 g
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Subgroup.subset_closure (mem i)

open Paper7.TreeGame in
example : ¬ Packs (Arrays.Example.Γ 2) (X 2) 2 1 :=
  no_packing (k := 1) (by decide)

open Paper7.TreeGame in
example : ¬ Packs (Arrays.Example.Γ 3) (Arrays.Example.T 3) 3 2 :=
  no_array_packing (k := 2) (by decide)

open Paper7.TreeGame in
example : Packs (Arrays.Example.Γ 2) (X 2) 3 2 :=
  (tree_upper 2).packs

open Paper7.TreeGame in
example : least 2 (Arrays.Example.T 2) ≤ 2 * least 2 (X 2) :=
  (radius_comparison (n := 2)).2

open Paper7.TreeGame in
example : DenseRange (fun x : X 2 => x) :=
  dense_image_of_moves (by decide) id measurable_id Function.injective_id {1}
    (fun x => ⟨1,Finset.mem_singleton_self _,one_smul _ x⟩)

open Paper7.TreeGame in
example : ∃ f : X 2 → X 2, Measurable f ∧ Function.Involutive f ∧
    ∀ x, (square (Graph 2)).Adj x (f x) := (theoremB_b 2 (by decide)).1

open Paper7.Arrays.Example in
example : DenseRange (fun x : T 2 => x) :=
  Patch.array_dense_image (by decide) id measurable_id Function.injective_id {1}
    (fun x => ⟨1,Finset.mem_singleton_self _,one_smul _ x⟩)

/- The complete-section estimate also works on noncompressions. -/
open Paper7.TreeGame in
example : ∃ p : EdgeField 2, (∀ i, Measurable (p i)) ∧ ∀ x, div p x = 0 := by
  have h : Barrier.Complete (turn (n := 2)) Set.univ := fun _ => ⟨[],Set.mem_univ _⟩
  obtain ⟨p,_,hp,_,hd,_⟩ := section_game_bound (by decide) id measurable_id
    Function.injective_id {1} (fun x => ⟨1,Finset.mem_singleton_self _,one_smul _ x⟩)
    MeasurableSet.univ h
  exact ⟨p,hp,fun x => by simpa using hd x⟩

/- The sample space and all the edge laws exist at the least allowed n. -/
example : TreeGame.StationaryInteriors 2 := TreeGame.stationary_interiors (by decide)

example : Nonempty (TreeGame.Port.Templates 3) := TreeGame.Port.templates (by decide)

/- Proposition 3 at n = 2, with positive geometric weights on both spaces. -/
open Paper7.TreeGame Paper7.Arrays.Example in
example :
    (∃ x : X 2, Garden.Estimate 2 (fun r => (1/2:ℝ)^r) (counts Set.univ x)) ∧
    (∃ y : T 2, Garden.Estimate 2 (fun r => (1/2:ℝ)^r) (arrayCounts Set.univ y)) := by
  let w := fun r : ℕ => (1/2:ℝ)^r
  have pos : ∀ r, 1 ≤ r → 0 < w r := by intro r _; unfold w; positivity
  have sum : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs := (summable_nat_add_iff 1).mpr sum
  have ht := (proposition3 (n := 2) (by decide)).1 Set.univ MeasurableSet.univ
    (fun _ => ⟨[],Set.mem_univ _⟩) w pos hs
  have ha := (proposition3 (n := 2) (by decide)).2 Set.univ MeasurableSet.univ
    (fun _ => ⟨[],Set.mem_univ _⟩) w pos hs
  exact ⟨⟨ht.choose,ht.choose_spec.1⟩,⟨ha.choose,ha.choose_spec.1⟩⟩

/- Dropping completeness is false even for the same weights. -/
open Paper7.TreeGame in
example : ¬ ∃ x : X 2, Garden.Estimate 2 (fun r => (1/2:ℝ)^r) (counts ∅ x) := by
  rintro ⟨x,⟨c,hc,h⟩,_⟩
  obtain ⟨r,hr⟩ := h.exists
  have e : counts ∅ x r = 0 := by simp [counts]
  rw [e] at hr
  exact (not_lt_of_ge hr) (by positivity)

/- The decorated game at radius zero has no exceptional color. -/
open Paper7.TreeGame Paper7.Arrays.Example Paper7.Threshold Paper7.Barrier Paper2.EdgeGame in
example : ∃ s : Fine.Choice 2 0 (id : T 2 → T 2), ∀ t : ℤ, ∀ i : Palette 2,
    Lower ((Fine.Decor.presentation 2).game s t) i 0 ∧
    Upper ((Fine.Decor.presentation 2).game s t) i 0 := by
  obtain ⟨s,⟨b,⟨hb,fine⟩,_⟩⟩ := Fine.arrays (n := 2) (r := 0) (by decide)
    id measurable_id Function.injective_id (fun x => ⟨[],le_rfl,by simp⟩)
  refine ⟨s,fun t i => ?_⟩
  have val := hb t i
  have e : b t i = 0 := by
    have := fine.positive_range t i
    have := fine.negative_range t i
    omega
  rwa [e] at val

/- Both regular subspaces are nonempty at the first allowed parameter. -/
open Paper7.Comeager in
example : (rigidTrees 2).Nonempty ∧ (freeArrays 2).Nonempty := by
  let : Nonempty (Arrays.Example.T 2) := Arrays.Example.nonempty 2 (by decide)
  exact ⟨(rigidTrees_large (by decide)).2.1.nonempty,(freeArrays_large (by decide)).2.1.nonempty⟩

/- Proposition 4 at the smallest allowed n, with no matching premise. -/
open Paper7.Exceptional Paper7.TreeGame Paper7.Arrays.Example in
example : Proposition4 2 (X 2) ∧ Proposition4 2 (T 2) :=
  Comeager.proposition4 (by decide)

/- A fixed point common to all labels cannot count as a neighbor. -/
example {I W : Type} [TopologicalSpace W] [Fintype I] (C : Sparse.Chart I W)
    (x : W) (fixed : ∀ i, C.τ i x = x) :
    ¬ (∀ A : Finset W, 2 * A.card ≤ (C.N Set.univ A).card) := by
  classical
  intro ex
  have e : C.N Set.univ {x} = ∅ := by
    ext y
    simp [Sparse.Chart.edge,fixed]
    exact fun h _ => h
  have bad := ex {x}
  rw [e] at bad
  simp at bad

open Paper7.TreeGame Paper7.Arrays.Example in
example (w : X 2 × Fin 2 ≃ᵐ X 2) :
    ∃ p : X 2 × Fin 2, ∀ g ∈ ({1} : Finset (Γ 2)), g • p.1 ≠ w p :=
  unbounded_moves w {1}

example : Stone.Amenable (Equiv.Perm (Fin 2)) (Fin 2) :=
  Stone.Amenable.finite_group _ _

open Paper7.TreeGame in
example : ¬ ∃ f : X 2 → X 2, Within 2 2 f := by
  rintro ⟨f,h⟩
  exact no_short_compression (by decide) (by decide) (.inl (by decide)) h

open Paper7.TreeGame in
example : 4 ≤ least 3 (X 3) := radius_four (by decide)

open Paper7.TreeGame Paper7.Arrays.Example in
example : 4 ≤ least 3 (T 3) := (radius_four (by decide : 3 ≤ 3)).trans radius_le

example : Layer.Partition (Layer.branchMap (n := 2)) := Layer.branch_partition 2

example : Recurrent.ExactCantor 2 := (theoremA 2 (by decide)).1

example : TreeGame.Tests 2 := theoremC.2.1 2 (by decide)

example (G : Type) [Group G] : Stone.Comparison G := Stone.comparison G

example : ¬ Nonempty (TreeGame.UnitRay.Family 2) :=
  TreeGame.UnitRay.no_family (by decide)

end Paper7.Audit

namespace Paper7.Audit

example : Copies.threshold (Arrays.Example.Γ 1) (TreeGame.X 1) = 1 := by
  simpa using (TreeGame.tree_threshold 1 le_rfl).spectrum.value le_rfl

example : Copies.threshold (Arrays.Example.Γ 3) (Arrays.Example.T 3) = 3 := by
  simpa using (Copies.tests 3 (by decide)).2

example : ¬Packs Auto.Line.Z Auto.Line.Z 2 1 := Auto.Line.obstruction 1 le_rfl

open Paper7.TreeGame.Covered in
example : ∃ ρ : Reservations, up 2 ρ [false] = 2 ∧ up 2 ρ [false,true] = 3 ∧
    up 2 ρ [true] = 3 ∧ Summable (W 2 ρ) := by
  let ρ : Reservations := fun w => w.isEmpty
  exact ⟨ρ,rfl,rfl,rfl,total ρ (by decide)⟩

example : Poles.Independent (FreeGroup ℕ) := Poles.free

example (x : TreeGame.X 2) (i : Threshold.Palette 2) (h : i ∈ (TreeGame.star x).inc) :
    (∑ c, TreeGame.flow [c] (TreeGame.rankSource c) (-1) i x) = 0 ∧
    (∑ c, TreeGame.flow [c] (TreeGame.rankSource c) 0 i x) = 1 := by
  simp [TreeGame.rank_score h]

section
open Paper7.Auto
example : ¬ (Meet.graph Examples.rays.f).Reachable (0:ℤ) (-1) :=
  fun h => Examples.ray_split ((Examples.rays.tree.one_orbit _ _).mpr h)
example (s : Unit → Unit → Unit) (B : ℕ) : ¬ Paper7.Barrier.ProfilesAt s (fun _ => 0) B () := by
  intro h
  obtain ⟨_,_,_,_,_,_,hb,_⟩ := h.two_walks
  exact Nat.not_succ_le_zero _ (hb 0).1
example {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] :
    (∫ _ : Ω, ∑ _ : Bool, (1 : ℝ) ∂μ) = ∫ _ : Ω, ∑ _ : Bool, (1 : ℝ) ∂μ :=
  Paper7.Barrier.edge_balance (fun _ : Bool => id) (fun _ => MeasureTheory.MeasurePreserving.id μ)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ => measurable_const)
    ⟨1,fun _ _ => by simp⟩ (fun _ _ => rfl)
end

noncomputable section
open Paper7.Recurrent

example : ∃ x, Stage.Valid 2 1 x := by
  obtain ⟨z⟩ := nonempty (n:=2) (by decide)
  exact ⟨z.val,(Stage.valid_iff (by decide : 2 ≤ 2) _).mpr ⟨z,fun _ _ _ _ => rfl⟩⟩

example : ¬ Stage.Valid 2 1 (fun _ => blank) := by
  intro h
  have z := (h 0 (by decide) 1 ⟨[],by simp [Before],rfl⟩).1
  simp [counts,blank] at z

example (z : Z 2) : ∃! x : Z 2, ∀ j, Agrees j (plan 2 j).start x.val z.val :=
  Stage.inverse_limit (by decide : 2 ≤ 2) (fun _ => z.val)
    (fun j => (Stage.valid_iff (by decide : 2 ≤ 2) _).mpr ⟨z,fun _ _ _ _ => rfl⟩)
    (fun _ _ _ _ _ _ _ => rfl)

example : (∑ i ∈ Finset.range 0, allowance 2 (i+1)) = 0 := by simp
example : (∑ i ∈ Finset.range 1, allowance 2 (i+1)) = 1/16 := by
  rw [allowance_partial]
  norm_num

example : ∃ P : FreeScores 2 2, Nonempty (Game.Values P) := by
  obtain ⟨P⟩ := free_scores ((upper_free 2).packs)
  exact ⟨P,Game.values (by decide) P⟩

example (x : Z 2) (a : Slot) :
    Walk.height [a,rev a] x = 0 := by
  simpa [Walk.height, moveTo] using congrArg (fun z => rise a x + z) (rise_rev a x)

example (x : Z 2) (a : Slot) :
    Walk.field [a] (fun _ => 1) a (rise a x) x = 1 := by
  simp [Walk.field_cuts, Walk.cuts, Walk.contribution, Walk.height,
    Direction.rev_ne a]

example : ∃ A : Paper7.Extension.Data Γ (Y 2) (Z 2), ¬Stone.Amenable Γ A.K := by
  obtain ⟨A,_,_,_,_,_,_,am⟩ := obstructions 2 (by decide)
  exact ⟨A,am⟩

example : ∃ L : Threshold.Levels 2, L.SingleTests 1 1 0 ∧ L.M (-1) ≤ 0 ∧ L.M 0 ≤ L.M (-1) := by
  let z : Threshold.Pair := ⟨fun _ => 0, fun _ => 0, rfl⟩
  let L := parameters (by decide : 2 ≤ 2) (fun _ _ => z) (fun _ _ _ => z)
  have m (t) : L.M t = 0 := Threshold.median_const 2 0
  refine ⟨L,?_, (m _).le, by rw [m,m]⟩
  constructor <;> intros <;>
    simp only [Threshold.Levels.Test, Threshold.Levels.W, m] <;>
    simp [Threshold.cutoff,
      Threshold.Levels.V, L, parameters, z, Threshold.Pair.v, Threshold.Pair.w]

end
end Paper7.Audit

#print axioms Paper7.Packs.restrict
#print axioms Paper7.ClopenEquiv.packs
#print axioms Paper7.ClopenEquiv.add_one
#print axioms Paper7.ClopenEquiv.above
#print axioms Paper7.packing_relation
#print axioms Paper7.doubling_threshold
#print axioms Paper7.compression_of_doubling
#print axioms Paper7.injective_over
#print axioms Paper7.range_over
#print axioms Paper7.omissions_over
#print axioms Paper7.pullback
#print axioms Paper7.schroeder_bernstein
#print axioms Paper7.spare_copy
#print axioms Paper7.doubling_iff_cover
#print axioms Paper7.dense_range_of_no_doubling
#print axioms Paper7.Flow.positive
#print axioms Paper7.Flow.round_measurable
#print axioms Paper7.Flow.round_locallyConstant
#print axioms Paper7.Flow.surplus_packs
#print axioms Paper7.Flow.surplus_clopen
#print axioms Paper7.Flow.mass
#print axioms Paper7.probability_criterion
#print axioms Paper7.spare_equivalence
#print axioms Paper7.Flow.HasProbability.no_compression
#print axioms Paper7.Flow.HasProbability.pushforward
#print axioms Paper7.Ranks.ranks
#print axioms Paper7.Ranks.rank_bijection
#print axioms Paper7.Threshold.Window.balance
#print axioms Paper7.Threshold.Window.cutoff_bound
#print axioms Paper7.Games.integerValue
#print axioms Paper7.Games.joinMixed
#print axioms Paper7.Games.cutoff_games
#print axioms Paper7.Threshold.tree_obstruction
#print axioms Paper7.Threshold.Crossings.obstruction
#print axioms Paper7.Arrays.bijective
#print axioms Paper7.Arrays.rearrangement
#print axioms Paper7.Arrays.continuous_record
#print axioms Paper7.Arrays.equivariant
#print axioms Paper7.Arrays.excluded
#print axioms Paper7.Arrays.Example.step_generates
#print axioms Paper7.Arrays.Example.array_space
#print axioms Paper7.Arrays.Example.array_upper
#print axioms Paper7.Arrays.Example.four_into_two
#print axioms Paper7.Arrays.Example.array_no_probability
#print axioms Paper7.Threshold.blank_majorant
#print axioms Paper7.Threshold.Pair.abs_bounds
#print axioms Paper7.Threshold.Levels.minimal_obstruction
#print axioms Paper7.Threshold.Levels.signed_obstruction
#print axioms Paper7.Pairing.past_card
#print axioms Paper7.Pairing.Launch.rank_borel
#print axioms Paper7.Pairing.pairing_borel
#print axioms Paper7.Pairing.pairing_baire_one
#print axioms Paper7.Pairing.theoremB_a_borel
#print axioms Paper7.Pairing.theoremB_a_baire
#print axioms Paper7.theoremB_a
#print axioms Paper7.Pairing.theoremB_a_finset
#print axioms Paper7.Pairing.theoremB_a_finite_moves
#print axioms Paper7.Pairing.SquareMatching.edges_borel
#print axioms Paper7.Pairing.SquareMatching.continuous_limit
#print axioms Paper7.Arrays.Example.array_two_matching
#print axioms Paper7.Lists.Rays.root
#print axioms Paper7.Lists.rays_iff_lists
#print axioms Paper7.Lists.compression
#print axioms Paper7.Lists.first_iff
#print axioms Paper7.Lists.frequent_compression
#print axioms Paper7.Scores.no_unopposed_process
#print axioms Paper7.Scores.no_radius_three_process
#print axioms Paper7.Scores.opposition_three
#print axioms Paper7.Scores.inequality10
#print axioms Paper7.Scores.Tree.two_fifths
#print axioms Paper7.Scores.proposition6_of_process
#print axioms Paper7.Scores.Dyadic.process_nonempty
#print axioms Paper7.Scores.Dyadic.marked_half
#print axioms Paper7.finite_obstruction
#print axioms Paper7.Threshold.equality_survives

#print axioms Paper7.TreeGame.tree_upper
#print axioms Paper7.TreeGame.phi_equivariant
#print axioms Paper7.TreeGame.phi_injective
#print axioms Paper7.TreeGame.realize
#print axioms Paper7.TreeGame.flow_balance
#print axioms Paper7.TreeGame.Routes.obstruction
#print axioms Paper7.TreeGame.no_packing
#print axioms Paper7.TreeGame.no_array_packing
#print axioms Paper7.TreeGame.theoremA_test_actions
#print axioms Paper7.TreeGame.cancellation_counterexample
#print axioms Paper7.TreeGame.no_neighbor
#print axioms Paper7.TreeGame.no_array_neighbor
#print axioms Paper7.TreeGame.prescribe
#print axioms Paper7.TreeGame.dense_ball
#print axioms Paper7.TreeGame.dense_covered
#print axioms Paper7.TreeGame.dense_image_of_moves
#print axioms Paper7.TreeGame.Division.no_clopen_division
#print axioms Paper7.TreeGame.no_clopen
#print axioms Paper7.TreeGame.no_array_clopen
#print axioms Paper7.TreeGame.theoremB_b
#print axioms Paper7.TreeGame.compression_regularity
#print axioms Paper7.TreeGame.terminal_field
#print axioms Paper7.TreeGame.section_game_bound
#print axioms Paper7.TreeGame.borel_game_bound
#print axioms Paper7.TreeGame.distance_and_records
#print axioms Paper7.TreeGame.distance_both
#print axioms Paper7.TreeGame.restrict_compression
#print axioms Paper7.TreeGame.radius_le
#print axioms Paper7.TreeGame.double_radius
#print axioms Paper7.TreeGame.radius_comparison
#print axioms Paper7.TreeGame.compression_equiv
#print axioms Paper7.TreeGame.dense_balls
#print axioms Paper7.TreeGame.Routes.cutoff_colors
#print axioms Paper7.TreeGame.growth_of_pieces
#print axioms Paper7.Extension.separate
#print axioms Paper7.Extension.Data.free
#print axioms Paper7.Extension.Data.fiber
#print axioms Paper7.Extension.Data.minimal
#print axioms Paper7.Extension.compact_extension
#print axioms Paper7.Greedy.stages
#print axioms Paper7.Greedy.color
#print axioms Paper7.Arrows.coloring
#print axioms Paper7.Arrows.Painting.involution
#print axioms Paper7.Arrows.Painting.equivariant
#print axioms Paper7.Arrows.Painting.measurable_array
#print axioms Paper7.Arrows.eliminate_loops
#print axioms Paper7.Arrows.Painting.tree_equivariant
#print axioms Paper7.Arrows.Painting.measurable_tree
#print axioms Paper7.Arrows.Painting.lift
#print axioms Paper7.Barrier.splice
#print axioms Paper7.Barrier.no_one_step
#print axioms Paper7.Barrier.clopen_congruence
#print axioms Paper7.Barrier.CutGames.optimal
#print axioms Paper7.Barrier.balanced_cutoffs
#print axioms Paper7.Barrier.not_baire_one
#print axioms Paper7.Barrier.discontinuous_open
#print axioms Paper7.Barrier.InteriorLaw.full
#print axioms Paper7.Barrier.Interior.distance_walks
#print axioms Paper7.Auto.theoremB_c_automorphism
#print axioms Paper7.Auto.FourStep.word_choices
#print axioms Paper7.Auto.FourStep.infinite_orbits
#print axioms Paper7.Auto.Tree.past_interval
#print axioms Paper7.Auto.Ranked.borel_component_order
#print axioms Paper7.Auto.theoremB_c_finset
#print axioms Paper7.Auto.theoremB_ac_finset
#print axioms Paper7.Auto.theoremB_ac_finite_moves
#print axioms Paper7.Auto.Examples.arrays
#print axioms Paper7.Auto.Examples.finite_impossible
#print axioms Paper7.Auto.transversal_of_rays
#print axioms Paper7.Auto.omissions_of_transversal
#print axioms Paper7.Auto.Transversal.integer_orbits
#print axioms Paper7.Auto.steps_iff_distance
#print axioms Paper7.Auto.section10
#print axioms Paper7.Auto.theoremC_rays
#print axioms Paper7.Auto.theoremC_rays_finset
#print axioms Paper7.Auto.Line.all_four
#print axioms Paper7.Auto.Line.finite_obstruction
#print axioms Paper7.Auto.FiniteCompression.transfer
#print axioms Paper7.Auto.some_power_compresses
#print axioms Paper7.Auto.universal_iff_halving
#print axioms Paper7.Auto.of_array
#print axioms Paper7.Auto.fc_iff_array
#print axioms Paper7.Auto.FC.down
#print axioms Paper7.Auto.universal_iff_fc
#print axioms Paper7.Auto.universal_iff_arrays
#print axioms Paper7.Auto.universal_iff_trees
#print axioms Paper7.Ordering.theoremB_c_lists
#print axioms Paper7.Ordering.theoremB_c_words
#print axioms Paper7.Ordering.theoremB_c_finite_words
#print axioms Paper7.Ordering.compatible_divisions
#print axioms Paper7.Ordering.compatible_finite
#print axioms Paper7.Ordering.array_divisions
#print axioms Paper7.Ordering.rays_of_omissions
#print axioms Paper7.Ordering.transversal_of_omissions
#print axioms Paper7.Ordering.Dyadic.stabilizes
#print axioms Paper7.Ordering.Dyadic.unbounded
#print axioms Paper7.Ordering.Dyadic.residue_mass
#print axioms Paper7.Ordering.Dyadic.no_compression
#print axioms Paper7.Ordering.Markers.theoremB_stable
#print axioms Paper7.Ordering.Markers.from_section
#print axioms Paper7.Growth.finite_kraft
#print axioms Paper7.Growth.prescription
#print axioms Paper7.Growth.root_rate
#print axioms Paper7.Growth.receipts

#print axioms Paper7.Patch.bijective
#print axioms Paper7.Patch.rewire
#print axioms Paper7.Patch.local_rule
#print axioms Paper7.Patch.extend
#print axioms Paper7.Patch.Model.dense_pull
#print axioms Paper7.Patch.from_windows
#print axioms Paper7.Patch.models
#print axioms Paper7.Patch.array_dense_balls
#print axioms Paper7.Patch.array_dense_image
#print axioms Paper7.Patch.array_regularity

#print axioms Paper7.Lists.Variable.first_iff
#print axioms Paper7.Lists.Variable.frequently_iff
#print axioms Paper7.Lists.Variable.partition
#print axioms Paper7.Lists.Variable.compression
#print axioms Paper7.Auto.variable_moves
#print axioms Paper7.Auto.variable_metric
#print axioms Paper7.Auto.variable_finset
#print axioms Paper7.Auto.listLimit_iff_variable
#print axioms Paper7.Lists.Mixed.stable
#print axioms Paper7.Lists.Mixed.frequent
#print axioms Paper7.Lists.Mixed.unbounded
#print axioms Paper7.Lists.Mixed.different_lengths
#print axioms Paper7.Lists.Mixed.compression
#print axioms Paper7.Lists.Mixed.no_limiting_rays
#print axioms Paper7.TreeGame.Network.joined
#print axioms Paper7.TreeGame.Network.alternating
#print axioms Paper7.TreeGame.Network.reserve
#print axioms Paper7.TreeGame.force_good
#print axioms Paper7.TreeGame.compression_boundary
#print axioms Paper7.TreeGame.selector
#print axioms Paper7.TreeGame.propagatingChoice
#print axioms Paper7.TreeGame.propagate
#print axioms Paper7.TreeGame.boundary_and_propagation
#print axioms Paper7.TreeGame.category_tree
#print axioms Paper7.TreeGame.category_array
#print axioms Paper7.TreeGame.array_ball
#print axioms Paper7.TreeGame.same_counts
#print axioms Paper7.TreeGame.growth_transfer
#print axioms Paper7.Comeager.invariant_core
#print axioms Paper7.Comeager.regularize
#print axioms Paper7.Comeager.refine_matching
#print axioms Paper7.Comeager.refine_relative
#print axioms Paper7.Comeager.doubling
#print axioms Paper7.Comeager.from_graph
#print axioms Paper7.Comeager.graphical_doubling
#print axioms Paper7.Comeager.Example.full
#print axioms Paper7.Exceptional.Core.reduction
#print axioms Paper7.Exceptional.Core.relatively_clopen
#print axioms Paper7.Exceptional.Core.omissions
#print axioms Paper7.Exceptional.Core.dense_complement
#print axioms Paper7.Exceptional.subtype_iff
#print axioms Paper7.Exceptional.from_single
#print axioms Paper7.Exceptional.from_matching
#print axioms Paper7.Exceptional.rooted
#print axioms Paper7.Exceptional.arrays

#print axioms Paper7.Bundle.probability
#print axioms Paper7.Bundle.preserves_length
#print axioms Paper7.Bundle.graph
#print axioms Paper7.Bundle.partition_point
#print axioms Paper7.Bundle.unique_point
#print axioms Paper7.TreeGame.Network.joined_measurable
#print axioms Paper7.TreeGame.Port.templates
#print axioms Paper7.TreeGame.Port.total
#print axioms Paper7.TreeGame.Port.sum_weight
#print axioms Paper7.TreeGame.Port.Templates.link_child
#print axioms Paper7.TreeGame.Port.Templates.link_parent
#print axioms Paper7.TreeGame.Port.Templates.Link.right
#print axioms Paper7.TreeGame.Port.Templates.Link.left
#print axioms Paper7.TreeGame.Port.Templates.stationary
#print axioms Paper7.TreeGame.Port.Templates.realize
#print axioms Paper7.TreeGame.stationary_interiors
#print axioms Paper7.TreeGame.sampled
#print axioms Paper7.TreeGame.lift_profile
#print axioms Paper7.TreeGame.physical_from_root
#print axioms Paper7.TreeGame.theorem2_tree
#print axioms Paper7.TreeGame.theorem2
#print axioms Paper7.TreeGame.ArrayReader.parent_phi
#print axioms Paper7.TreeGame.ArrayReader.cont
#print axioms Paper7.TreeGame.array_distance_and_records
#print axioms Paper7.TreeGame.array_joint
#print axioms Paper7.TreeGame.rooted_records
#print axioms Paper7.TreeGame.tree_records
#print axioms Paper7.TreeGame.array_records
#print axioms Paper7.Barrier.Interior.records_at
#print axioms Paper7.Barrier.Interior.joint_at
#print axioms Paper7.Barrier.ProfilesAt.binary
#print axioms Paper7.Barrier.RecordsAt.count

#print axioms Paper7.TreeGame.Covered.path_iff_word
#print axioms Paper7.TreeGame.Covered.regions
#print axioms Paper7.TreeGame.Covered.component_and_balls
#print axioms Paper7.TreeGame.Covered.covered_walks
#print axioms Paper7.Barrier.fine_games
#print axioms Paper7.Barrier.FineCut.vanishes
#print axioms Paper7.Barrier.FineCut.nonzero
#print axioms Paper7.TreeGame.Routes.fine_cutoffs
#print axioms Paper7.TreeGame.Fine.rooted
#print axioms Paper7.TreeGame.Fine.Array.equation
#print axioms Paper7.TreeGame.Fine.Array.reflection
#print axioms Paper7.TreeGame.Fine.Array.Presentation.profile
#print axioms Paper7.TreeGame.Fine.Decor.presentation
#print axioms Paper7.TreeGame.Fine.arrays
#print axioms Paper7.TreeGame.CutExample.flow_eq
#print axioms Paper7.TreeGame.CutExample.crossings
#print axioms Paper7.TreeGame.CutExample.score
#print axioms Paper7.TreeGame.CutExample.exact_value
#print axioms Paper7.TreeGame.CutExample.sigma_one
#print axioms Paper7.TreeGame.CutExample.classification
#print axioms Paper7.TreeGame.Network.joined_by_type
#print axioms Paper7.TreeGame.Orchard.complete
#print axioms Paper7.TreeGame.Orchard.Completion.full
#print axioms Paper7.TreeGame.Orchard.realize
#print axioms Paper7.TreeGame.orchard
#print axioms Paper7.TreeGame.Garden.coloring_ordered
#print axioms Paper7.TreeGame.Garden.Coloring.distinct
#print axioms Paper7.TreeGame.Garden.Coloring.terminal_count
#print axioms Paper7.TreeGame.Garden.piece
#print axioms Paper7.TreeGame.Garden.piece_of_inside
#print axioms Paper7.TreeGame.Garden.section_pieces
#print axioms Paper7.TreeGame.Garden.full_level
#print axioms Paper7.TreeGame.Garden.incomparable
#print axioms Paper7.TreeGame.Garden.profile_type
#print axioms Paper7.TreeGame.Garden.simultaneous
#print axioms Paper7.TreeGame.Garden.RaysAt.profiles
#print axioms Paper7.TreeGame.Garden.Plan.choose_plan
#print axioms Paper7.TreeGame.Garden.Plan.attach
#print axioms Paper7.TreeGame.Garden.Plan.at_radius
#print axioms Paper7.TreeGame.Garden.Plan.result
#print axioms Paper7.Barrier.ProfilesAt.escaping
#print axioms Paper7.Barrier.ProfilesAt.holes
#print axioms Paper7.Barrier.ProfilesAt.holes_reach
#print axioms Paper7.TreeGame.empty_section_count
#print axioms Paper7.TreeGame.growth_joint
#print axioms Paper7.TreeGame.proposition3_tree
#print axioms Paper7.TreeGame.proposition3_array
#print axioms Paper7.TreeGame.proposition3_omitted_tree
#print axioms Paper7.TreeGame.proposition3_omitted_array
#print axioms Paper7.TreeGame.proposition3
#print axioms Paper7.Comeager.forest_links
#print axioms Paper7.Comeager.forest_expansion
#print axioms Paper7.Comeager.tagged_expansion
#print axioms Paper7.Patch.change_one
#print axioms Paper7.Patch.break_period
#print axioms Paper7.Patch.moved_dense
#print axioms Paper7.Comeager.free_forest
#print axioms Paper7.Comeager.freeArrays_large
#print axioms Paper7.Comeager.array_forest
#print axioms Paper7.Comeager.tree_forest
#print axioms Paper7.Comeager.tree_regular
#print axioms Paper7.Comeager.rigid_large_of_dense
#print axioms Paper7.TreeGame.UnitRay.of_compression
#print axioms Paper7.TreeGame.UnitRay.iff_radius_one
#print axioms Paper7.TreeGame.UnitRay.Family.backtrace
#print axioms Paper7.TreeGame.UnitRay.Family.measurable_height
#print axioms Paper7.TreeGame.UnitRay.Family.rise
#print axioms Paper7.TreeGame.UnitRay.Cover.transport
#print axioms Paper7.TreeGame.UnitRay.Cover.disjoint
#print axioms Paper7.TreeGame.UnitRay.Cover.nonbacktracking
#print axioms Paper7.TreeGame.UnitRay.reroot
#print axioms Paper7.TreeGame.UnitRay.realizes
#print axioms Paper7.TreeGame.UnitRay.physical_iff

#print axioms Paper7.TreeGame.Fine.Decor.Encode.surjective
#print axioms Paper7.TreeGame.Fine.Decor.Center.reflection
#print axioms Paper7.TreeGame.Fine.Decor.range_game
#print axioms Paper7.TreeGame.Period.modify
#print axioms Paper7.TreeGame.Period.separate
#print axioms Paper7.TreeGame.moved_or_inactive
#print axioms Paper7.Comeager.rigidTrees_large
#print axioms Paper7.Comeager.regular_parts
#print axioms Paper7.Comeager.graph_borel
#print axioms Paper7.Comeager.matching_of_mu16
#print axioms Paper7.Comeager.proposition4_of_mu16
#print axioms Paper7.Sparse.Chart.perfect
#print axioms Paper7.Sparse.Chart.remove_pair
#print axioms Paper7.Sparse.Chart.mate
#print axioms Paper7.Sparse.Chart.near_cluster
#print axioms Paper7.Sparse.Chart.portion_packing
#print axioms Paper7.Sparse.Chart.loss
#print axioms Paper7.Sparse.Chart.small_loss
#print axioms Paper7.Sparse.Chart.hall_clusters
#print axioms Paper7.Sparse.Chart.reserve_zero
#print axioms Paper7.Sparse.Chart.reserve_bound
#print axioms Paper7.Sparse.Chart.local_of_same
#print axioms Paper7.Sparse.Chart.patch
#print axioms Paper7.Sparse.Chart.delete_patch
#print axioms Paper7.Sparse.Chart.visit
#print axioms Paper7.Sparse.Chart.limit
#print axioms Paper7.Sparse.Chart.full_of_expansion
#print axioms Paper7.Sparse.tagged_zero
#print axioms Paper7.Sparse.tagged_borel
#print axioms Paper7.Sparse.Tagged.moving_clopen
#print axioms Paper7.Sparse.Tagged.whole
#print axioms Paper7.Sparse.Tagged.restrict
#print axioms Paper7.Sparse.tagged
#print axioms Paper7.Comeager.matching_of_regular
#print axioms Paper7.Comeager.proposition4
#print axioms Paper7.Comeager.forest_matching
#print axioms Paper7.Comeager.ordinary_matchings
#print axioms Paper7.Unrestricted.towers
#print axioms Paper7.Unrestricted.colors
#print axioms Paper7.Unrestricted.absorb
#print axioms Paper7.Unrestricted.merge
#print axioms Paper7.Unrestricted.onto
#print axioms Paper7.Unrestricted.copies_orbit
#print axioms Paper7.Unrestricted.orbit_iso
#print axioms Paper7.Types.label_range
#print axioms Paper7.Types.presentation
#print axioms Paper7.Types.join_copies
#print axioms Paper7.Types.eq_iff
#print axioms Paper7.Types.represent
#print axioms Paper7.Types.add_eq
#print axioms Paper7.Types.zero_eq
#print axioms Paper7.Types.packs_of_moves
#print axioms Paper7.Types.related_of_equiv
#print axioms Paper7.Types.restrict
#print axioms Paper7.Types.le_iff
#print axioms Paper7.Types.multiples
#print axioms Paper7.Types.packs_of_le
#print axioms Paper7.TreeGame.type_obstruction
#print axioms Paper7.TreeGame.orbit_comparison
#print axioms Paper7.TreeGame.unbounded_moves
#print axioms Paper7.Stone.error_hasSum
#print axioms Paper7.Stone.Amenable.pullback
#print axioms Paper7.Stone.Amenable.finite_group
#print axioms Paper7.Stone.dense
#print axioms Paper7.Stone.hat
#print axioms Paper7.Stone.eval_smul
#print axioms Paper7.Stone.proj_smul
#print axioms Paper7.Stone.bits_injective
#print axioms Paper7.Stone.zero
#print axioms Paper7.Stone.complexity
#print axioms Paper7.Stone.measurable_eval
#print axioms Paper7.Stone.lift_code
#print axioms Paper7.Stone.lift_pack
#print axioms Paper7.Stone.Rearrange.symm
#print axioms Paper7.Stone.comparison_finite
#print axioms Paper7.Stone.amplify
#print axioms Paper7.Stone.split_of_pack
#print axioms Paper7.Stone.fine_of_split
#print axioms Paper7.Stone.rearrange_of_split
#print axioms Paper7.Stone.compare_model
#print axioms Paper7.Stone.whole_model
#print axioms Paper7.Stone.subset_model
#print axioms Paper7.Stone.proposition1_whole
#print axioms Paper7.Stone.proposition1_subset
#print axioms Paper7.Stone.proposition1

-- Begin additions for successive meetings
#print axioms Paper7.MarksGame.Schedule.force
#print axioms Paper7.MarksGame.Board.continuous_play
#print axioms Paper7.MarksGame.full_shift
#print axioms Paper7.MarksGame.Table.of_not_free
#print axioms Paper7.MarksGame.Table.domain_measurable
#print axioms Paper7.MarksGame.extend_partition
#print axioms Paper7.MarksGame.free_partition
#print axioms Paper7.Layer.selfSimilar_of
#print axioms Paper7.Layer.branchMap_injective
#print axioms Paper7.Layer.letter_generates
#print axioms Paper7.Layer.branch_partition
#print axioms Paper7.Layer.compact_shift
#print axioms Paper7.Layer.factor_shift
#print axioms Paper7.Layer.select_factor
#print axioms Paper7.Layer.H_finite
#print axioms Paper7.Layer.incoming_unique
#print axioms Paper7.Layer.parent_range
#print axioms Paper7.Layer.Coloring.ranges
#print axioms Paper7.Layer.coloring
#print axioms Paper7.Layer.Coloring.measurable_star
#print axioms Paper7.LayerProbability.layers
#print axioms Paper7.LayerProbability.generated
#print axioms Paper7.LayerProbability.failure_limit
#print axioms Paper7.Layer.choose_layers
#print axioms Paper7.Layer.Realization.marginal
#print axioms Paper7.Layer.successive_layers
#print axioms Paper7.TreeGame.build_levels
#print axioms Paper7.TreeGame.Levels.assemble
#print axioms Paper7.TreeGame.Meetings.enumerate
#print axioms Paper7.TreeGame.Meetings.law
#print axioms Paper7.TreeGame.Meetings.positive_limit
#print axioms Paper7.TreeGame.lemma5
#print axioms Paper7.TreeGame.score_impossible
#print axioms Paper7.TreeGame.short_counts
#print axioms Paper7.TreeGame.ShortData.capacity
#print axioms Paper7.TreeGame.ShortData.promote
#print axioms Paper7.TreeGame.no_short_compression
#print axioms Paper7.TreeGame.theoremC_radii
#print axioms Paper7.TreeGame.Fine.Choice.opposition
#print axioms Paper7.TreeGame.Fine.Choice.promote
#print axioms Paper7.TreeGame.Meetings.below_iff_translate
#print axioms Paper7.TreeGame.binary_meetings
#print axioms Paper7.TreeGame.Clean.meeting
#print axioms Paper7.TreeGame.binary_counts
#print axioms Paper7.TreeGame.Fine.Choice.marked_excursion
#print axioms Paper7.TreeGame.Fine.Choice.proposition6
#print axioms Paper7.Recurrent.Direction.exists_direction
#print axioms Paper7.Recurrent.Walk.balance
#print axioms Paper7.Recurrent.Family.scores
#print axioms Paper7.TreeGame.exchange
#print axioms Paper7.TreeGame.proposition6
#print axioms Paper7.TreeGame.proposition6_of_radius
#print axioms Paper7.Recurrent.guarded
#print axioms Paper7.Recurrent.Direction.exists_compass
#print axioms Paper7.Recurrent.Direction.Compass.no_entry
#print axioms Paper7.Recurrent.free_scores
#print axioms Paper7.Recurrent.Game.values
#print axioms Paper7.Recurrent.Game.Values.cancel
#print axioms Paper7.Recurrent.Game.Values.patch_cost
#print axioms Paper7.Recurrent.Game.Values.single_cost
#print axioms Paper7.Recurrent.Game.Values.raw_singles
#print axioms Paper7.Recurrent.Game.Values.contradiction_of_patch
#print axioms Paper7.Recurrent.target_height
#print axioms Paper7.Recurrent.Game.Values.patch_costs
#print axioms Paper7.Recurrent.free_lower
#print axioms Paper7.Recurrent.free_minimal
#print axioms Paper7.theoremA
#print axioms Paper7.TreeGame.Fine.Choice.geodesic_opposition
#print axioms Paper7.TreeGame.Fine.Choice.physical
#print axioms Paper7.theoremB
#print axioms Paper7.theoremC
#print axioms Paper7.TreeGame.tests
#print axioms Paper7.theoremA_consequences
#print axioms Paper7.Recurrent.free_minimal_consequences
#print axioms Paper7.Copies.packs_iff
#print axioms Paper7.TreeGame.exchange_schedule
#print axioms Paper7.TreeGame.Fine.Choice.counting
#print axioms Paper7.Stone.Ports.peel
#print axioms Paper7.Stone.Ports.core_path
#print axioms Paper7.Stone.Ports.weight_pair
#print axioms Paper7.Stone.Ports.outside
#print axioms Paper7.Stone.Ports.complete
#print axioms Paper7.Stone.comparison_of_ports
#print axioms Paper7.Stone.comparison
#print axioms Paper7.TreeGame.exchange_schedule_at
#print axioms Paper7.TreeGame.radius_bound_of_exchange
#print axioms Paper7.TreeGame.Fine.Choice.NormalAt.physical
#print axioms Paper7.TreeGame.Exchange.ScheduleAt.limit_traffic
#print axioms Paper7.TreeGame.no_section
#print axioms Paper7.TreeGame.UnitRay.no_physical_rays
#print axioms Paper7.TreeGame.UnitRay.no_family
#print axioms Paper7.Capped.Seed.order
#print axioms Paper7.Capped.Seed.simple
#print axioms Paper7.Capped.Cone.countable
#print axioms Paper7.Capped.Spectrum.perforation
#print axioms Paper7.Capped.Spectrum.failure
#print axioms Paper7.Capped.countable_seed
#print axioms Paper7.Capped.clopen_threshold
#print axioms Paper7.Capped.Realizes.threshold
#print axioms Paper7.Capped.free_clopen_threshold
#print axioms Paper7.Capped.free_clopen_threshold_iff
#print axioms Paper7.Recurrent.recurrent
#print axioms Paper7.Recurrent.conditional_extension
#print axioms Paper7.Recurrent.finite_return
#print axioms Paper7.Recurrent.many_arrivals
#print axioms Paper7.Recurrent.free_dense
#print axioms Paper7.Recurrent.free
#print axioms Paper7.Recurrent.orbit_infinite
#print axioms Paper7.Recurrent.height_gap
#print axioms Paper7.Recurrent.finite_round
#print axioms Paper7.Recurrent.Stage.erase_letter
#print axioms Paper7.Recurrent.Stage.erase_word
#print axioms Paper7.Recurrent.Stage.visible_erase
#print axioms Paper7.Recurrent.Stage.erase_fix
#print axioms Paper7.Recurrent.Stage.through
#print axioms Paper7.Recurrent.Stage.valid_iff
#print axioms Paper7.Recurrent.Stage.restrict_eq
#print axioms Paper7.Recurrent.Stage.closed
#print axioms Paper7.Recurrent.Stage.inverse_limit
#print axioms Paper7.Recurrent.allowance_partial
#print axioms Paper7.Recurrent.allowance_sum
#print axioms Paper7.Recurrent.allowance_strict
#print axioms Paper7.Recurrent.known_across
#print axioms Paper7.Recurrent.fresh_head
#print axioms Paper7.Recurrent.Game.good_history
#print axioms Paper7.Recurrent.Game.inward_blank
#print axioms Paper7.Recurrent.Game.same_on_free
#print axioms Paper7.Recurrent.Game.zero_on_free
#print axioms Paper7.Recurrent.Direction.simple_cycle
#print axioms Paper7.Recurrent.Walk.height_eq
#print axioms Paper7.Recurrent.Walk.mem_cuts
#print axioms Paper7.Recurrent.Walk.field_cuts
#print axioms Paper7.Recurrent.Game.Values.pair_sum
#print axioms Paper7.Recurrent.lift_embedding
#print axioms Paper7.Recurrent.dense_images
#print axioms Paper7.Recurrent.closed_target
#print axioms Paper7.Recurrent.open_cover
#print axioms Paper7.Recurrent.not_amenable
#print axioms Paper7.Recurrent.obstructions
#print axioms Paper7.Threshold.Levels.scaled_slope
#print axioms Paper7.Threshold.Levels.entry_estimate
#print axioms Paper7.Threshold.Levels.sharp_entries
#print axioms Paper7.Auto.Ranked.cut_past
#print axioms Paper7.Auto.Ranked.acyclic
#print axioms Paper7.Auto.Ranked.follows_parent
#print axioms Paper7.Auto.Ranked.one_end
#print axioms Paper7.Pairing.figure4
#print axioms Paper7.Lists.figure5
#print axioms Paper7.Pairing.Launch.unique_visit
#print axioms Paper7.Pairing.past_borel
#print axioms Paper7.Auto.Shift.omitted
#print axioms Paper7.Auto.omission_level
#print axioms Paper7.Barrier.ProfilesAt.two_walks
#print axioms Paper7.Barrier.edge_balance
#print axioms Paper7.TreeGame.Port.total_of_children
#print axioms Paper7.TreeGame.Covered.slots
#print axioms Paper7.TreeGame.Covered.children
#print axioms Paper7.TreeGame.Covered.total
#print axioms Paper7.TreeGame.Covered.Scheme.link_child
#print axioms Paper7.TreeGame.Covered.Scheme.link_parent
#print axioms Paper7.TreeGame.Covered.Scheme.stationary
#print axioms Paper7.TreeGame.Covered.Scheme.realize
#print axioms Paper7.TreeGame.Covered.parent_step
#print axioms Paper7.TreeGame.Covered.mixed
#print axioms Paper7.Copies.threshold_top
#print axioms Paper7.Copies.threshold_eq
#print axioms Paper7.Copies.Spectrum.value
#print axioms Paper7.Copies.tests
#print axioms Paper7.Euclidean.Partition.mass
#print axioms Paper7.Euclidean.rigid
#print axioms Paper7.Euclidean.equal_volume
#print axioms Paper7.Euclidean.cancel
#print axioms Paper7.Slutsky.compact_flow
#print axioms Paper7.Slutsky.borel_flow
#print axioms Paper7.TreeGame.rankSource_iff
#print axioms Paper7.TreeGame.rank_score
#print axioms Paper7.Auto.Line.obstruction
#print axioms Paper7.Auto.Line.compression_only
#print axioms Paper7.Capped.clopen_image
#print axioms Paper7.Capped.same_tables
#print axioms Paper7.SmallGroup.unpack
#print axioms Paper7.SmallGroup.keep
#print axioms Paper7.SmallGroup.restrict_free
#print axioms Paper7.SmallGroup.clopen_subset
#print axioms Paper7.SmallGroup.failure
#print axioms Paper7.SmallGroup.free_perforation
#print axioms Paper7.Poles.undo
#print axioms Paper7.Poles.continuous_step
#print axioms Paper7.Poles.dynamics
#print axioms Paper7.Poles.NorthSouth.conjugate
#print axioms Paper7.Poles.free
#print axioms Paper7.Regular.comparison
#print axioms Paper7.TreeGame.Fine.Geodesic.Lift.bijective_word
#print axioms Paper7.TreeGame.Fine.Geodesic.Lift.covered
#print axioms Paper7.TreeGame.Fine.Geodesic.Lift.move_root
#print axioms Paper7.TreeGame.InputsBelow.physical
#print axioms Paper7.TreeGame.Meetings.physical_path
#print axioms Paper7.Layer.H_card
#print axioms Paper7.Layer.labels_card
#print axioms Paper7.Layer.rep_card
#print axioms Paper7.TreeGame.Exchange.Regular.measurable_traffic
#print axioms Paper7.TreeGame.Exchange.Regular.measurable_potential
#print axioms Paper7.TreeGame.Exchange.both_decrease
#print axioms Paper7.TreeGame.Fine.Choice.traffic_bounds
#print axioms Paper7.TreeGame.Fine.Choice.net_eq_traffic
#print axioms Paper7.TreeGame.Fine.Choice.NormalAt.opposed_counts
#print axioms Paper7.TreeGame.Fine.Choice.NormalAt.only_forward
#print axioms Paper7.TreeGame.Fine.Choice.depth_three
#print axioms Paper7.Scores.Meeting.strict
#print axioms Paper7.Scores.Tree.four_generations
#print axioms Paper7.Scores.weight_examples
#print axioms Paper7.Scores.figure7_scores
#print axioms Paper7.TreeGame.exceptional_bounds
#print axioms Paper7.Auto.universal_iff_tree_rays
#print axioms Paper7.Auto.negative_iff_all_radii
#print axioms Paper7.Types.display_splice
#print axioms Paper7.RelativePacks.spare_copy
#print axioms Paper7.RelativePacks.doubling_iff_cover
#print axioms Paper7.Auto.add_unchanged
#print axioms Paper7.Auto.regroup_three
#print axioms Paper7.Auto.FC.relative_two_of_three
#print axioms Paper7.Greedy.maximal
#print axioms Paper7.Extension.separate_three
#print axioms Paper7.Arrows.Painting.lift_exact
#print axioms Paper7.TreeGame.array_nonempty
#print axioms Paper7.Typed.rooted_iso
#print axioms Paper7.Typed.Interior.unique
#print axioms Paper7.TreeGame.Covered.interior_unique
#print axioms Paper7.TreeGame.theorem2_full
#print axioms Paper7.TreeGame.lemma5_full
#print axioms Paper7.TreeGame.Fine.Geodesic.Lift.suffix_counts
#print axioms Paper7.ClopenEquiv.divide
#print axioms Paper7.TreeGame.division_at_threshold
#print axioms Paper7.TreeGame.two_stars
#print axioms Paper7.TreeGame.rankMap_bijective
#print axioms Paper7.TreeGame.figure1
