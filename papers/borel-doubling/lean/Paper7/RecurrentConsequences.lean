import Paper7.RecurrentConsequencesSpectrum
import Paper7.TheoremA

/-!
# Paper 7, §§1.1 and 2.1. Consequences of Theorem A

The free minimal action witnesses every conclusion at once. Its
amplifications carry the action of the product with the permutation
group of all labels. The density assertion concerns arbitrary Borel
self-injections given by finitely many such moves.
-/

noncomputable section
open Function Set Classical TopologicalSpace
open scoped Paper7.Auto
namespace Paper7

namespace Recurrent

/-- All the topological data, packing and equivalence classifications,
absence of invariant probability and small amplification density for
one and the same free minimal Cantor action. -/
def ClassifiedCantor (n : ℕ) : Prop :=
  ∃ A : Paper7.Extension.Data Γ (Y n) (Z n), A.j = Subtype.val ∧
    letI : MeasurableSpace A.K := borel _
    Nonempty A.K ∧ CompactSpace A.K ∧ MetrizableSpace A.K ∧ ZeroDimensionalSpace A.K ∧
    PerfectSpace A.K ∧ ContinuousConstSMul Γ A.K ∧ MulAction.IsMinimal Γ A.K ∧
    (∀ g : Γ, g ≠ 1 → ∀ x : A.K, g • x ≠ x) ∧ Surjective A.proj ∧
    Copies.Spectrum Γ A.K n ∧ ∀ m, 1 ≤ m → m < n →
      Exceptional.DenseImages (Γ × Equiv.Perm (Fin m)) (A.K × Fin m)

theorem ExactCantor.consequences {n : ℕ} (h : ExactCantor n) : ClassifiedCantor n := by
  obtain ⟨A,e,ne,compact,metric,zero,perfect,cont,minimal,free,onto,upper,lower⟩ := h
  let : MeasurableSpace A.K := borel _
  let : BorelSpace A.K := ⟨rfl⟩
  exact ⟨A,e,ne,compact,metric,zero,perfect,cont,minimal,free,onto,
    Copies.spectrum upper lower,fun _ hm small => Copies.dense upper lower hm small⟩

theorem free_minimal_consequences (n : ℕ) (hn : 2 ≤ n) : ClassifiedCantor n :=
  (free_minimal n hn).consequences

end Recurrent

namespace TreeGame
open Arrays.Example (Γ T)

theorem Exact.spectrum {n : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [MulAction (Γ n) Y] (h : Exact n Y) : Copies.Spectrum (Γ n) Y n := by
  let := Arrays.Example.countable n
  obtain ⟨_,_,_,_,_,upper,lower⟩ := h
  exact Copies.spectrum upper lower

end TreeGame

theorem theoremA_consequences (n : ℕ) (hn : 2 ≤ n) :
    Recurrent.ClassifiedCantor n ∧
    Copies.Spectrum (Arrays.Example.Γ n) (TreeGame.X n) n ∧
    Copies.Spectrum (Arrays.Example.Γ n) (Arrays.Example.T n) n := by
  obtain ⟨cantor,tree,array⟩ := theoremA n hn
  exact ⟨cantor.consequences,tree.spectrum,array.spectrum⟩

end Paper7
