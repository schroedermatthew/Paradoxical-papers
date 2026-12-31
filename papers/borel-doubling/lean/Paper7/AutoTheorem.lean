import Paper7.AutoMoves
import Paper7.AutoComponents

/-!
# Paper 7, §9.1. The four-step automorphism of Theorem B(c)

The action hypothesis is absence of an invariant Borel probability.
In dimension zero the words for the automorphism and its inverse are
both pointwise limits of locally constant choices. Both graph bounds
include reachability, even for a nongenerating finite move family.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing

variable {G X I : Type} [Group G] [MulAction G X]
    [TopologicalSpace X] [MeasurableSpace X]

/-- Bound in the actual orbit graph, in both directions. -/
def FourStep (s : I → G) (F : X ≃ᵐ X) : Prop :=
  Traversal (moves s) F ∧ ∀ x,
    (orbitGraph s).Reachable x (F x) ∧ (orbitGraph s).dist x (F x) ≤ 4 ∧
    (orbitGraph s).Reachable x (F.symm x) ∧ (orbitGraph s).dist x (F.symm x) ≤ 4

theorem Traversal.toFourStep {s : I → G} {F : X ≃ᵐ X} (h : Traversal (moves s) F) :
    FourStep s F :=
  ⟨h,fun x => ⟨(h.1.bounded x).1,(h.1.bounded x).2,h.2.1.bounded x⟩⟩

theorem FourStep.infinite_orbits {s : I → G} {F : X ≃ᵐ X} (h : FourStep s F) (x : X) :
    (Set.range (fun n : ℕ => F^[n] x)).Infinite := h.1.2.2 x

theorem FourStep.no_period {s : I → G} {F : X ≃ᵐ X} (h : FourStep s F) (x : X)
    {n : ℕ} (hn : 0 < n) : F^[n] x ≠ x := by
  intro e
  have hp : Function.IsPeriodicPt F n x := e
  apply h.infinite_orbits x
  refine (Set.finite_range (fun i : Fin n => F^[i.val] x)).subset ?_
  rintro _ ⟨m,rfl⟩
  exact ⟨⟨m%n,Nat.mod_lt m hn⟩,hp.iterate_mod_apply m⟩

variable [BorelSpace X] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] [Nonempty X]

/-- The four-step part of Theorem B(c), in any finite alphabet whose
products cover the group. -/
theorem theoremB_c_automorphism [Fintype I] (s : I → G)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (no : ¬ Flow.HasProbability G X) :
    ∃ F : X ≃ᵐ X, FourStep s F := by
  obtain ⟨a,r,ha,hr⟩ := ranked_labels s hgen no
  obtain ⟨F,hF⟩ := traversal_of_rank (pad s) a r ha hr
  exact ⟨F,hF.strip.toFourStep⟩

/-- The four-step part of Theorem B(c) for the paper's prescribed finite
symmetric generating set. The underlying space can be compact Hausdorff. -/
theorem theoremB_c_automorphism_finset (no : ¬ Flow.HasProbability G X) (S : Finset G)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    ∃ F : X ≃ᵐ X, FourStep (fun i : S => i.val) F :=
  theoremB_c_automorphism _ (generator_words S hs hg) no

/-- The countable-group version of the four-step conclusion, requiring no
generation assumption and in fact valid for any group. -/
theorem theoremB_c_automorphism_finite_moves (no : ¬ Flow.HasProbability G X) :
    ∃ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) ∧
      ∃ F : X ≃ᵐ X, FourStep (fun i : S => i.val) F := by
  obtain ⟨k,s,a,r,ha,hr⟩ := some_ranked_labels no
  obtain ⟨F,hF⟩ := traversal_of_rank s a r ha hr
  obtain ⟨S,hs,e,he⟩ := symmetric_alphabet s
  exact ⟨S,hs,F,(hF.rename (fun i : S => i.val) e he).toFourStep⟩

end Paper7.Auto

