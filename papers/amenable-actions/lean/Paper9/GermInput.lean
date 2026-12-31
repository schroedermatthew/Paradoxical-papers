import Paper9.GermRestrictions
import Paper9.GermConjugacy
import Paper9.GermCard

/-! Bridge from (T1)–(T3) to the germ system lemmas. -/
open Set TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ZeroDimensionalSpace X] {r : X → X → Prop}

def TameInput.tame (h : TameInput r) : Tame X where
  r := r
  eqv := h.eqv
  closed := ProperOver.closed h.proper
  fin := h.fin
  bound := h.bound
  move := h.move

instance (h : TameInput r) : h.tame.Proper := ⟨h.proper⟩

omit [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X] in
theorem Tame.input (E : Tame X) [E.Proper] : TameInput E.r :=
  ⟨E.eqv,E.fin,E.bound,Tame.Proper.compact (E := E),T3.of_move E.move⟩

theorem lemma6 [SecondCountableTopology X] (h : TameInput r) : Common h.tame univ :=
  common h.tame isClopen_univ

end Paper9.Germ
