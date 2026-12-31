import Paper7.StoneOutside
import Paper7.StoneAugment
import Paper7.StonePortsPack

/-! # Clopen comparison for the action used in Proposition 1

We prove the 3-to-2 implication of Liu, Ma and Wu, Theorem B, directly
for transformation actions. A clopen packing yields three alternatives
with at most one conflict apiece. Average the prohibitions obtained by
peeling each finite slice of an orbit. Complete the resulting matching
by the finite-core argument of Glasner and Liu, Lemma 3.2 and Proposition 3.3.
-/

namespace Paper7.Stone

theorem comparison (G : Type) [Group G] : Comparison G := by
  apply comparison_of_ports
  intro V X _ _ _ _ _ P L am
  obtain ⟨s,cs,ok,core⟩ := P.outside am L
  exact P.complete s cs ok core

end Paper7.Stone
