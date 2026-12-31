import Paper9.EmbedRigid
import Paper9.StabilizerPriority
import Paper9.OrbitGRadical

/-! §§8–9. Rigidity, finite priority lists, and the finite radical. -/
open scoped Pointwise
namespace Paper9
open Embed

theorem lemma26 {P : Type} [Group P] (p : LocallyVirtuallyPolycyclic P)
    (H : Subgroup P) (t : P) (le : H ≤ MulAut.conj t • H) :
    H = MulAut.conj t • H :=
  le_antisymm le (by_contra fun h => p.rigid t H ⟨le,h⟩)

/-- Put the finite priority set first and order the remainder by index.
Every step of a continuing run has W outside the priority set.
No such run can visit pairwise distinct states indefinitely. -/
theorem lemma27 {S : Type} [Countable S] (p : Moves S) :
    ∃ first : S → Finset S, ∀ H Z : ℕ → S, Function.Injective H →
      ¬ ∀ j, ∃ W ∈ p.post (H j) (Z j), W ∉ first (H j) ∧
        ∃ K, (K ∈ first (H j) ∨ idx K ≤ idx W) ∧ Z (j+1) = p.jump K W :=
  ⟨p.priority,p.no_path⟩

namespace OrbitG
theorem lemma33a {D : Type} [Group D] (p : VirtuallyPolycyclic D) :
    ∃ N : Subgroup D, N.Normal ∧ Finite N ∧
      ∀ M : Subgroup D, M.Normal → Finite M → M ≤ N :=
  ⟨radical D,inferInstance,radical_finite p,fun M _ _ => le_radical M⟩

end OrbitG
end Paper9
