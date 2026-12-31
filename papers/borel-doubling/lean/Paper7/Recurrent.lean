import Paper7.FreeThreshold
import Paper7.RecurrentBudget
import Paper7.RecurrentFree
import Paper7.RecurrentPrescribe
import Paper7.RecurrentTiming

/-! # Paper 7 §5. The recurrent compact shift and its free part

The construction of the recurrent space, its clopen rank bijection
and the density of its invariant free part do not use the lower bound.
The last theorem separates the compact extension of §7.5 from
the free-part lower bound supplied in TheoremA.
-/

noncomputable section
open Function Set TopologicalSpace Topology
namespace Paper7.Recurrent

variable {n : ℕ}

instance : MeasurableSpace (Z n) := borel _
instance : BorelSpace (Z n) := ⟨rfl⟩

theorem recurrent (hn : 2 ≤ n) :
    Nonempty (Z n) ∧ CompactSpace (Z n) ∧ MetrizableSpace (Z n) ∧
    ZeroDimensionalSpace (Z n) ∧ PerfectSpace (Z n) ∧
    ContinuousConstSMul Γ (Z n) ∧ MulAction.IsMinimal Γ (Z n) ∧
    ClopenEquiv Γ (Z n) (n+1) n ∧ IsGδ (freePart n) ∧ Dense (freePart n) :=
  ⟨nonempty hn,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,upper n _,free_gdelta n,free_dense hn⟩

theorem upper_free (n : ℕ) : ClopenEquiv Γ (Y n) (n+1) n :=
  Paper7.Extension.pull_clopen (fun y : Y n => y.val) continuous_subtypeVal
    (fun _ _ => rfl) (upper n (plan n))

theorem conditional_extension (hn : 2 ≤ n)
    (lower : ∀ k, 1 ≤ k → k < n → ¬ Packs Γ (Y n) (k+1) k) :
    ∃ A : Paper7.Extension.Data Γ (Y n) (Z n), A.j = Subtype.val ∧
      letI : MeasurableSpace A.K := borel _
      Nonempty A.K ∧ CompactSpace A.K ∧ MetrizableSpace A.K ∧ ZeroDimensionalSpace A.K ∧
      PerfectSpace A.K ∧ ContinuousConstSMul Γ A.K ∧ MulAction.IsMinimal Γ A.K ∧
      (∀ g : Γ, g ≠ 1 → ∀ x : A.K, g • x ≠ x) ∧ Surjective A.proj ∧
      ClopenEquiv Γ A.K (n+1) n ∧ ∀ k, 1 ≤ k → k < n → ¬ Packs Γ A.K (k+1) k := by
  let : Nonempty (Y n) := free_nonempty hn
  exact Paper7.Extension.compact_extension (fun y : Y n => y.val) IsEmbedding.subtypeVal
    (fun _ _ => rfl) free (upper n (plan n)) lower

end Paper7.Recurrent