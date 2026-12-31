import Paper2.Models
import Paper2.Union

noncomputable section
open TopologicalSpace
namespace Paper2
variable {d : ℕ}

/-- The diagonal construction in §9, including invariant mass. -/
def CanBuildDiagonal (d : ℕ) : Prop :=
  ∀ (t : ℕ) (g : Fin t → ℕ), 0 < t → (∀ i, 0 < g i) →
    ∃ F : Forest d (d+1), HasInvariantProb F.G.pairs ∧
      ∃ v : F.V → Fin (d+1) → Fin t → ℕ,
        F.G.Valid v ∧ IsLocallyConstant v ∧ (∀ a, ∑ i, v a i = g) ∧
        F.G.DiagonalLists g

/-- Corollary 5 for common palettes. The realization with full Borel spectrum
comes from Theorem 1. No minimality is required after taking the sum. -/
theorem corollary5_of_diagonal (hd : 3 ≤ d)
    (hdiag : CanBuildDiagonal d) (hr : Realization d)
    (M S : AddSubmonoid ℕ) :
    (∃ F : Forest d (d+1), HasInvariantProb F.G.pairs ∧
      F.G.clopenSpectrum = M ∧ F.G.borelSpectrum = S) ↔ d ∈ M ∧ M ≤ S := by
  constructor
  · rintro ⟨F,_,rfl,rfl⟩
    exact Graph.degree_and_inclusion F.regular
  rintro ⟨hm,hms⟩
  obtain ⟨H,hH⟩ := hr M ⊤ ⟨hm,le_top,by simp⟩
  obtain ⟨t,g,ht,hg,he⟩ := positive_generators (by omega) (hms hm)
  obtain ⟨F,hp,v,hv,hl,hs,lists⟩ := hdiag t g ht (fun i => (hg i).1)
  obtain ⟨hc,hb'⟩ := Graph.diagonal_spectra hd F.regular hv hl hs lists
  obtain ⟨gr,ga,gp,gc,gb⟩ := Graph.corollary5_sum F.G H.G hms F.regular F.acyclic
    hp (hc.trans he) (hb'.trans he) H.regular H.acyclic hH.clopen hH.edges.perfect
  have : BorelSpace (F.V ⊕ H.V) := Graph.sum_borelSpace
  have : PerfectSpace (F.V ⊕ H.V) := Graph.sum_perfectSpace
  let R : Forest d (d+1) :=
    { V := F.V ⊕ H.V, G := F.G.disjointSum H.G, regular := gr, acyclic := ga }
  exact ⟨R,gp,gc,gb⟩

end Paper2
