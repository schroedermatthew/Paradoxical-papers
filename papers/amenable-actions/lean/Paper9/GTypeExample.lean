import Paper9.GTypeFinal
import Paper9.ReiterChecks

/-! §3.2. On a single unit with two isotropy arrows, Theorem B(b)
holds while two copies of the unit still do not fit into one. -/

open Set
noncomputable section
namespace Paper9.Cut.Etale.ReiterChecks

/-- A nontrivial isotropy group satisfies the hypotheses of Theorem B(b). -/
theorem comparison :
    ∀ s t : two.S, ∀ n : ℕ, 0 < n → (n+1) • s ≤ n • t → s ≤ t :=
  Printed.theoremBb two (two.ample_iff.mpr inferInstance) uniform

/-- Distinct labels do not give two destinations. -/
theorem no_double :
    let s := two.ofUnits (univ : Set (Unit × Unit)) isClopen_univ
    ¬ (2 : ℕ) • s ≤ s := by
  intro s h
  have le : (2 : ℕ) • s ≤ (1 : ℕ) • s := by rwa [one_smul]
  obtain ⟨p⟩ := (two.units_le
    (A := (univ : Set (Unit × Unit))) (B := univ) isClopen_univ isClopen_univ 2 1).mp le
  let x : ↥(univ : Set (Unit × Unit)) := ⟨((),()),mem_univ _⟩
  have e := (p.inj 0 1 x x (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)).1
  exact (by decide : (0 : Fin 2) ≠ 1) e

end Paper9.Cut.Etale.ReiterChecks
