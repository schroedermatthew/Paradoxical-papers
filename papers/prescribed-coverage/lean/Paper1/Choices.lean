import Mathlib.Topology.Compactness.Compact

/-!
# Paper 1: choices from finite sets by compactness (Sections 1.4 and 2.3)
-/

namespace Paper1

/-- **Compactness for choices from finite sets**, as in Sections 1.4 and 2.3. Each index `a` has a finite
nonempty set `β a` of possible choices, and for any two indices there is a condition on the two choices.
If the conditions among finitely many indices can always be met, then all conditions can be met at once.
The product of the finite sets is compact, and each condition is closed because it depends on two
coordinates. -/
theorem exists_choice_of_finite {α : Type*} {β : α → Type*} [∀ a, Finite (β a)]
    [∀ a, Nonempty (β a)] (R : ∀ a a', β a → β a' → Prop)
    (h : ∀ J : Finset α, ∃ f : ∀ a, β a, ∀ a ∈ J, ∀ a' ∈ J, R a a' (f a) (f a')) :
    ∃ f : ∀ a, β a, ∀ a a', R a a' (f a) (f a') := by
  classical
  letI : ∀ a, TopologicalSpace (β a) := fun _ => ⊥
  haveI : ∀ a, DiscreteTopology (β a) := fun _ => ⟨rfl⟩
  have hcl : ∀ p : α × α, IsClosed {f : ∀ a, β a | R p.1 p.2 (f p.1) (f p.2)} := fun p =>
    (isClosed_discrete {q : β p.1 × β p.2 | R p.1 p.2 q.1 q.2}).preimage
      ((continuous_apply p.1).prodMk (continuous_apply p.2))
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hcl fun s => by
    -- finitely many conditions mention finitely many indices
    obtain ⟨f, hf⟩ := h (s.image Prod.fst ∪ s.image Prod.snd)
    refine ⟨f, Set.mem_iInter₂.2 fun p hp => hf _ ?_ _ ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  exact ⟨f, fun a a' => Set.mem_iInter.1 hf (a, a')⟩

end Paper1
