import Paper7.StoneAugmentStep
import Paper7.StoneAugmentClopen
import Paper7.StoneCorePath

/-! # Completing the clopen port selection

Two passes at each depth remove all remaining walks of that depth.
Every originally uncovered vertex lies in a finite core, so it is
covered after finitely many passes. Compactness gives a common stage.
-/

noncomputable section
open Function Set
namespace Paper7.Stone.Ports
variable {V : Type} [TopologicalSpace V] (P : Ports V)

def stage (s : V → Option (Fin 3)) : ℕ → V → Option (Fin 3)
  | 0 => s
  | d+1 => P.update (P.update (stage s d) false d) true d

theorem stage_spec {s : V → Option (Fin 3)} (cs : IsLocallyConstant s)
    (vs : P.Valid s) (d : ℕ) :
    IsLocallyConstant (P.stage s d) ∧ P.Valid (P.stage s d) ∧ P.Clear (P.stage s d) d := by
  induction d with
  | zero =>
    exact ⟨cs,vs,fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ d ih =>
    rw [stage]
    have A := P.update_change (P.stage s d) false d
    have B := P.update_change (P.update (P.stage s d) false d) true d
    refine ⟨P.update_lc (P.update_lc ih.1 false d) true d,B.valid (A.valid ih.2.1),?_⟩
    have first := A.keep ih.2.2
    have second := B.keep first.1
    intro x hx r hr a w
    obtain lt|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr)
    · exact second.1 x hx r lt a w
    · obtain ⟨nt,h⟩ := second.2 x hx a w
      have nf := (first.2 x (B.covered x hx) a h).1
      cases a <;> contradiction

theorem complete [CompactSpace V] (s : V → Option (Fin 3)) (cs : IsLocallyConstant s)
    (vs : P.Valid s) (core : ∀ x, s x = none → P.Core x) :
    ∃ t : V → Option (Fin 3), IsLocallyConstant t ∧ P.Valid t ∧ ∀ x, t x ≠ none := by
  let U (d : ℕ) := {x | P.stage s d x ≠ none}
  have op (d : ℕ) : IsOpen (U d) :=
    ((P.stage_spec cs vs d).1.isClosed_fiber none).isOpen_compl
  have mono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro d x hx empty
    have A := P.update_change (P.stage s d) false d
    have B := P.update_change (P.update (P.stage s d) false d) true d
    exact hx (A.covered x (B.covered x empty))
  have cover : univ ⊆ ⋃ d, U d := by
    intro x _
    apply mem_iUnion.mpr
    by_cases hx : s x = none
    · obtain ⟨S,hxS,hs⟩ := core x hx
      refine ⟨S.card+1,?_⟩
      intro empty
      have ok := P.stage_spec cs vs (S.card+1)
      obtain ⟨r,le,a,w⟩ := P.core_path ok.2.1 empty S hxS hs
      exact ok.2.2 x empty r (Nat.lt_succ_of_le le) a w
    · exact ⟨0,hx⟩
  obtain ⟨d,hd⟩ := isCompact_univ.elim_directed_cover U op cover mono.directed_le
  have ok := P.stage_spec cs vs d
  exact ⟨P.stage s d,ok.1,ok.2.1,fun x => hd (mem_univ x)⟩

end Paper7.Stone.Ports