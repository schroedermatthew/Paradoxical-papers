import Paper5.PeriodTest
import Paper5.AEAmbient
import Paper5.AEBoundary
import Paper5.AETransfer

/-! # Proposition 2 from a clopen representative (§3.3)

For threshold one use the boundary of the free group. For higher
thresholds first obtain the type of the generator as a clopen set,
then take all piecewise translations of that set as the new group.
-/

noncomputable section
open TopologicalSpace
namespace Paper5.AE
open AEMonoid

variable {q k : ℕ}

/-- The deduction from the clopen representative works for any ambient
action realizing the indicated type, even if the clopen is not invariant. -/
theorem from_representative {G Z : Type} [Group G] [TopologicalSpace Z]
    [CompactSpace Z] [MetrizableSpace Z] [ZeroDimensionalSpace Z]
    [MulAction G Z] [ContinuousConstSMul G Z] {A : Set Z}
    (hk : 0 < k) (ha : IsClopen A)
    (rep : ∀ i j : ℕ, Moves G (stack A i) (stack A j) ↔ i • u q k = j • u q k) :
    period (fullGroup G A) A = k ∧
    ∀ i j : ℕ, i ≠ j → (Equidecomp (fullGroup G A) A i j ↔
      q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp ha.1.isCompact
  have step := (rep q (q+k)).mpr (relation q k)
  have move := transfer ha hk step
  have spectrum (i j : ℕ) (ne : i ≠ j) :=
    ((move i j).trans (rep i j)).trans (pattern q k i j ne)
  refine ⟨?_,spectrum⟩
  have first := (move q (q+k)).mpr step
  exact period_of_spectrum hk first fun i j _ _ ne e => ((spectrum i j ne).mp e).2.2

/-- Proposition 2, second proof. The countable group and the compact
metrizable zero-dimensional space may depend on the two parameters.
The same action realizes the equivalence at all unequal copy counts. -/
theorem proposition2 (hq : 0 < q) (hk : 0 < k) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (X : Type) (_ : TopologicalSpace X)
      (_ : Nonempty X) (_ : CompactSpace X) (_ : MetrizableSpace X) (_ : ZeroDimensionalSpace X)
      (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
      period Γ X = k ∧ ∀ i j : ℕ, i ≠ j → (Equidecomp Γ X i j ↔
        q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i) := by
  by_cases h1 : q = 1
  · subst q
    exact ⟨FreeGroup (Fin (k+1)), inferInstance, FreeGroup.toWord_injective.countable,
      Paper4.ends (Fin (k+1)), inferInstance, inferInstance, inferInstance,
      (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ Paper4.ends (Fin (k+1)))).metrizableSpace,
      inferInstance, inferInstance, inferInstance, Boundary.proposition2_one hk⟩
  · obtain ⟨act,cts,A,ha,ne,rep⟩ := clopen_generator hq hk
    have : Countable (FreeGroup (Letters q k)) := FreeGroup.toWord_injective.countable
    have : CompactSpace A := isCompact_iff_compactSpace.mp ha.1.isCompact
    exact ⟨fullGroup (FreeGroup (Letters q k)) A, inferInstance, inferInstance,
      A, inferInstance, ne.to_subtype, inferInstance, Topology.IsEmbedding.subtypeVal.metrizableSpace,
      inferInstance, inferInstance, inferInstance, from_representative hk ha rep⟩

end Paper5.AE
