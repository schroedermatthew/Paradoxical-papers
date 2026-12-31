import Paper7.AutoJoint

/-!
# Paper 7, Theorem B(a),(c). One suitable finite symmetric set

Symmetrize the underlying finite move family of a single ranked parent
forest. Its matching, infinite traversal and finite orders all use this
same graph, independently of the required length.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing Paper7.Ordering

variable {G X I : Type} [Group G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
  [Fintype I]

section Shared
variable (s : I → G) (a : X → I) (r : X → ℕ) (ha : Regular a)
  (hr : ∀ x, r x < r (parent (moves s) a x))

include ha hr

theorem match_of_regular :
    ∃ w : X → Word I, Regular w ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have hg (i) : Continuous (moves s (X := X) i) := continuous_const_smul (s i)
  have hg' (i) : Continuous (moves s (X := X) i).symm := continuous_const_smul (s i)⁻¹
  by_cases h : ZeroDimensionalSpace X
  · obtain ⟨u,hl,he⟩ := ha.2 h
    obtain ⟨w,hw,hi,hn⟩ := pairing_baire_one (moves s) hg hg' a r hr u hl he
    exact ⟨w,Stable.regular hw,hi,hn⟩
  · obtain ⟨w,hw,_,hi,hn⟩ := pairing_borel (moves s) (fun i => (hg i).measurable)
      (fun i => (hg' i).measurable) a ha.1 r hr
    exact ⟨w,⟨hw,fun h' => (h h').elim⟩,hi,hn⟩

theorem common_matching (S : Finset G) (e : I → S) (he : ∀ i, (e i).val = s i) :
    ∃ w : X → Word S, SquareMatching S w := by
  obtain ⟨w,hw,hi,hn⟩ := match_of_regular s a r ha hr
  have hb := hw.comp (relabel e)
  refine ⟨_,squareMatching_of_words S _ hb.1 (partner_measurable _ _ hb.1) ?_ ?_ hb.2⟩
  · simpa only [Function.comp_apply,eval_relabel s S e he] using hi
  · intro x
    apply in_square
    simpa only [Function.comp_apply,eval_relabel s S e he] using hn x

theorem common_divisions (S : Finset G) (e : I → S) (he : ∀ i, (e i).val = s i) :
    FiniteOrders (orbitGraph (X := X) (fun i : S => i.val)) := by
  let D : Forest I X :=
    ⟨moves s,a,r,hr,fun i => (continuous_const_smul (s i)).measurable,
      fun i => (continuous_const_smul (s i)⁻¹).measurable,ha.1⟩
  apply finiteOrders_of_divisions
  apply D.divisions
  intro i x
  exact Steps.edge ⟨e i,congrArg (fun u => u • x) (he i)⟩

end Shared

variable [CompactSpace X] [T2Space X] [Nonempty X]

/-- The countable-group clause of Theorem B(a),(c), in fact for arbitrary
groups. Choose a single finite symmetric set simultaneously for matching,
infinite orbits, ordered lists, cycles and the §8.4 diameter bound. -/
theorem theoremB_ac_finite_moves (no : ¬ Flow.HasProbability G X) :
    ∃ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) ∧
      (∃ w : X → Word S, SquareMatching S w) ∧
      (∃ F : X ≃ᵐ X, FourStep (fun i : S => i.val) F) ∧
      FiniteOrders (orbitGraph (X := X) (fun i : S => i.val)) := by
  obtain ⟨k,s,a,r,ha,hr⟩ := some_ranked_labels no
  obtain ⟨F,hF⟩ := traversal_of_rank s a r ha hr
  obtain ⟨S,hs,e,he⟩ := symmetric_alphabet s
  exact ⟨S,hs,common_matching s a r ha hr S e he,
    ⟨F,(hF.rename (fun i : S => i.val) e he).toFourStep⟩,
    common_divisions s a r ha hr S e he⟩

/-- Theorem B(a),(c) in one prescribed symmetric generating alphabet. -/
theorem theoremB_ac_finset (no : ¬ Flow.HasProbability G X) (S : Finset G)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    (∃ w : X → Word S, SquareMatching S w) ∧
    (∃ F : X ≃ᵐ X, FourStep (fun i : S => i.val) F) ∧
    FiniteOrders (orbitGraph (X := X) (fun i : S => i.val)) :=
  ⟨theoremB_a_finset no S hs hg,theoremB_c_finset no S hs hg⟩

end Paper7.Auto

