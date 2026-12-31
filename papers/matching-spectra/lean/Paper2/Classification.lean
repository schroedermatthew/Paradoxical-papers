import Paper2.Models
import Paper2.LayoutMinimal
import Paper2.LayoutSpectra
import Paper2.LayoutTable
import Paper2.LayoutTopology

/-! Theorem 1, realization. First construct the named matchings.
The union of the pieces with the same color preserves their spectra. -/
noncomputable section
open Classical TopologicalSpace
namespace Paper2
open Layout
variable {d m t : ℕ}

/-- §§6–8. Build the forest at the depth selected by the finite tests. -/
theorem complete_forest (hd : 3 ≤ d) (hm : 0 < m)
    (n : Fin (d-1) → ℕ) (g : Fin t → ℕ) {M S : AddSubmonoid ℕ}
    (hM : AddSubmonoid.closure (insert d (Set.range g)) = M)
    (hS : AddSubmonoid.closure (insert d (Set.range n)) = S)
    (ht : ∀ k, StarTable d m k (Sum.elim n g) → k ∈ S) :
    ∃ F : Forest d (d+1), F.Realizes M S := by
  have h₂ : 2 ≤ d := by omega
  have : MetrizableSpace (Space h₂ hm n g) := space_metrizable h₂ hm n g
  have : ZeroDimensionalSpace (Space h₂ hm n g) := space_zero h₂ hm n g
  have : PerfectSpace (Space h₂ hm n g) := space_perfect h₂ hm n g
  have : BorelSpace (Space h₂ hm n g) := space_borel h₂ hm n g
  obtain ⟨μ,P⟩ := seed h₂ hm n g hd
  obtain ⟨H,J⟩ := P.join
  obtain ⟨T,_,hr,ha⟩ := actual_table h₂ hm n g hd J
  obtain ⟨hmin,hno,hw⟩ := J.dynamics P T hr (reach_aux h₂ hm n g J)
  obtain ⟨hc,hb⟩ := spectra h₂ hm n g hd J T hr ha hM hS ht
  let F : Forest d (d+1) :=
    { V := Space h₂ hm n g
      G := T.recoloring.graph
      regular := T.recolored_regular
      acyclic := T.acyclic J.acyclic }
  let E := T.recoloring.relabel
  have hmin' : T.recoloring.graph.Minimal := by
    unfold Graph.Minimal
    rw [T.graph_eq]
    exact hmin
  refine ⟨F,hmin',fun h => hno (E.probability.mp h),E.clopen_eq.trans hc,E.lists hb,?_,?_⟩
  · intro k
    change k ∈ T.recoloring.graph.wordSpectrum ↔ _
    rw [E.word_eq,← hc]
    exact hw k
  · exact fun _ h he => Graph.expansion F.regular (by omega) F.acyclic h he

/-- Theorem 1, sufficiency for every admissible pair. -/
theorem realization (hd : 3 ≤ d) : Realization d := by
  rintro M S ⟨hdM,hMS,hfin⟩
  obtain ⟨t,g,_,hg,hM⟩ := positive_generators (by omega) hdM
  obtain ⟨n,m,hm,_,hS,ht⟩ := exists_obstruction_depth hd hdM hMS hfin (fun i => (hg i).2)
  exact complete_forest hd hm n g hM hS ht

end Paper2
