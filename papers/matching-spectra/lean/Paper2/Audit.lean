import Paper2.PrintedExamples
import Paper2.ThresholdChecks
import Paper2.Paper
import Paper2.Opening
import Paper2.FiniteStars
import Paper2.Injection
import Paper2.ContinuousInjection
import Paper2.TowerLimit
import Paper2.Splitting
import Paper2.Transport
import Paper2.SignedPartitions
import Paper2.Category
import Paper2.CantorBernstein
import Paper2.Interchange
import Paper2.Reconnection
import Paper2.Complement
import Paper2.TerminalCells
import Paper2.StreamFilling
import Paper2.SignedFamily
import Paper2.Recolor
import Paper2.OldRestriction
import Paper2.Layout
import Paper2.Twins
import Paper2.SignedCentral
import Paper2.RootedGame
import Paper2.RootedCover
import Paper2.RootedPlay
import Paper2.Adjoin
import Paper2.TowerRealization
import Paper2.FamilyAdjoin
import Paper2.SlotBlock
import Paper2.BlockPackage
import Paper2.NumericalExamples

/-! Paper 2. Check dependencies of the main results and exercise the boundary cases. -/
noncomputable section
namespace Paper2
variable {d t : ℕ}

namespace Printed

open TopologicalSpace

/-- §1.1 with arbitrary finite colors. There is no acyclicity or
minimality condition on the input to either classification. -/
structure CantorGraph (d : ℕ) where
  V : Type
  I : Type
  [palette : Fintype I]
  [top : TopologicalSpace V]
  [meas : MeasurableSpace V]
  [borel : BorelSpace V]
  [compact : CompactSpace V]
  [metrizable : MetrizableSpace V]
  [zeroDim : ZeroDimensionalSpace V]
  [perfect : PerfectSpace V]
  [nonempty : Nonempty V]
  G : Graph V I
  regular : G.Regular d

attribute [instance] CantorGraph.palette CantorGraph.top CantorGraph.meas CantorGraph.borel
  CantorGraph.compact CantorGraph.metrizable CantorGraph.zeroDim CantorGraph.perfect
  CantorGraph.nonempty

def forget {n : ℕ} (F : Forest d n) : CantorGraph d where
  V := F.V
  I := Fin n
  G := F.G
  regular := F.regular

/-- Theorem 1, with all §1.1 graphs on the necessity side and the
minimal, optimal-palette forest with all four extra conclusions on the other. -/
theorem theorem1 (hd : 3 ≤ d) (M S : AddSubmonoid ℕ) :
    ((∃ X : CantorGraph d, ¬ HasInvariantProb X.G.pairs ∧
        X.G.clopenSpectrum = M ∧ X.G.borelSpectrum = S) ↔ Admissible d M S) ∧
    (Admissible d M S → ∃ F : Forest d (d+1), F.Realizes M S) := by
  refine ⟨⟨?_,?_⟩,realization hd M S⟩
  · rintro ⟨X,h,rfl,rfl⟩
    exact Graph.theorem1_necessary X.regular (by omega) h
  · intro ha
    obtain ⟨F,h⟩ := realization hd M S ha
    exact ⟨forget F,h.noProb,h.clopen,h.edges.perfect⟩

/-- Proposition 2 in terms of continuous injections of copied vertices. -/
theorem proposition2 (hd : 3 ≤ d) (X : CantorGraph d) (h : ¬ HasInvariantProb X.G.pairs) :
    ∃ N, ∀ k ≥ N,
      (∀ A : Set X.V, A = X.G.left ∨ A = X.G.leftᶜ →
        ∃ f : A × Fin k → (Aᶜ : Set X.V) × Fin k, Continuous f ∧ Function.Injective f ∧
          ∀ p, X.G.graph.Adj p.1.val (f p).1.val) ∧
      (∃ p : X.V → Graph.Instructions X.I k, X.G.IsMatching p ∧ BaireOne p) := by
  obtain ⟨N,hN⟩ := Graph.eventual_instructions X.regular (by omega) h
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨⟨u,hu,lu⟩,⟨v,hv,lv⟩,hm⟩ := hN k hk
  refine ⟨?_,hm⟩
  rintro A (rfl | rfl)
  · exact hu.exists_continuous_injection X.G.left_isSide lu
  · exact hv.exists_continuous_injection X.G.right_isSide lv

/-- Corollary 5 for arbitrary graphs, with forest witnesses. -/
theorem corollary5 (hd : 3 ≤ d) (M S : AddSubmonoid ℕ) :
    ((∃ X : CantorGraph d, HasInvariantProb X.G.pairs ∧
        X.G.clopenSpectrum = M ∧ X.G.borelSpectrum = S) ↔ d ∈ M ∧ M ≤ S) ∧
    (d ∈ M ∧ M ≤ S → ∃ F : Forest d (d+1), HasInvariantProb F.G.pairs ∧
      F.G.clopenSpectrum = M ∧ F.G.borelSpectrum = S) := by
  have build := (Paper2.corollary5 hd M S).mpr
  refine ⟨⟨?_,?_⟩,build⟩
  · rintro ⟨X,_,rfl,rfl⟩
    exact Graph.degree_and_inclusion X.regular
  · intro ha
    obtain ⟨F,hf,hc,hb⟩ := build ha
    exact ⟨forget F,hf,hc,hb⟩

/-- Corollary 9, stating the exact set of disagreements in either direction. -/
theorem corollary9 (ht : 2 ≤ t) (hd : max (t+2) (2*t-1) ≤ d) :
    ∃ n, ∃ F : Forest d n, ∃ H : Forest d (d+1),
      F.G.Minimal ∧ H.G.Minimal ∧ ¬HasInvariantProb F.G.pairs ∧ ¬HasInvariantProb H.G.pairs ∧
      F.G.clopenSpectrum = H.G.clopenSpectrum ∧ F.G.borelSpectrum = H.G.borelSpectrum ∧
      F.G.wordSpectrum ≠ H.G.wordSpectrum ∧
      ∀ k, (¬ (k ∈ F.G.wordSpectrum ↔ k ∈ H.G.wordSpectrum)) ↔ 1 ≤ k ∧ k < t := by
  obtain ⟨n,F,H,hf,hh,hp,hq,hc,hb,allW,ne,diff⟩ := corollary9_full ht hd
  refine ⟨n,F,H,hf,hh,hp,hq,hc,hb,ne,fun k => ?_⟩
  have e := Set.ext_iff.mp diff k
  rw [allW] at e ⊢
  simpa [Set.mem_sdiff,Set.mem_Ico] using e

end Printed

end Paper2

open Paper2
#print axioms Pairing.Splitting.split_tagged
#print axioms Forest.Threshold.subtraction
#print axioms complement_value
#print axioms figure_five
#print axioms Graph.perfect_iff_fractions
#print axioms slot_example
#print axioms four_six_rows
#print axioms Printed.theorem1
#print axioms Printed.proposition2
#print axioms Printed.corollary5
#print axioms Printed.corollary9
#print axioms Graph.eventual_instructions
#print axioms Graph.proposition3
#print axioms Graph.theorem1_necessary
#print axioms theorem1
#print axioms corollary5
#print axioms threshold_of_construction
#print axioms corollary9_full
#print axioms Marks.Moves.direction_of_returns
#print axioms Marks.Moves.exists_iota
#print axioms EdgeGame.table
example {V I : Type} [TopologicalSpace V] [Fintype I] [CompactSpace V] (G : Paper2.Graph V I) :
    G.CopiedWords 0 := (Graph.mem_wordSpectrum_iff_copiedWords 0).mp G.wordSpectrum.zero_mem
example : ¬ ∃ f, RowEquations 3 (fun _ : Unit => 7) f 11 := by
  rw [three_seven_example]; omega
example : ∃ f, RowEquations 3 (fun _ : Unit => 7) f 14 := by
  rw [three_seven_example]; omega
example : (1:ℕ) • BoxCone.total 2 4 ≠ (2*1 : ℕ) • BoxCone.total 2 4 := by
  rw [Ne,BoxCone.threshold]
  omega
example : (2:ℕ) • BoxCone.total 2 4 = (2*2 : ℕ) • BoxCone.total 2 4 :=
  (BoxCone.threshold 2).mpr (.inr le_rfl)
example : ∀ k : ℕ, (k = 5 ∨ k = 8 ∨ k = 11) →
    (∃ a b c : ℕ, k = 3*a + 5*b + 7*c) ∧ ¬ ∃ a c : ℕ, k = 3*a + 7*c :=
  fun k => (figure_one k).mpr


#print axioms Graph.baire_of_covers
#print axioms Graph.Minimal.clopen_coverage_iff
#print axioms Graph.Covers.no_unused
#print axioms Graph.borelSpectrum_eq_inter
#print axioms Graph.coverage_lists_necessary
#print axioms Graph.Named.splitting
#print axioms Graph.Named.filling
#print axioms Graph.Named.LocalAvoidance.canAvoid
#print axioms Rooted.Rows.missing_colors
#print axioms Rooted.Rows.complete_terminal
#print axioms Rooted.Rows.Stage.reciprocal
#print axioms Forest.BlockConstruction.prescribedSide
#print axioms theorem6
#print axioms theorem6_asymmetric
#print axioms cone_embedding
#print axioms diagonal_realization
#print axioms EdgeGame.borelDeterminacy
#print axioms GaleStewartGame.borel_determinacy
#print axioms Rooted.canBuildDiagonal
#print axioms Filling.split_family
#print axioms Filling.permitted_homeomorph
#print axioms Ambient.countable_ambient
#print axioms Graph.Named.lemma4
#print axioms Graph.Named.lemma8
#print axioms Graph.Named.exceptional
#print axioms Graph.Named.adjoin_acyclic
#print axioms Towers.lemma7
#print axioms Towers.signed_return
#print axioms ValueStage.realize
#print axioms Rooted.Menu.integer_values
#print axioms Rooted.Rows.obstruction
#print axioms Rooted.Rows.diagonal_lists
#print axioms Rooted.Rows.coverage
#print axioms Rooted.Rules.Kinds.realize_tree
#print axioms Graph.adjoin_family
#print axioms Graph.central_pair
#print axioms Sheets.build
#print axioms Rooted.Rows.cell_nonempty
#print axioms complete_forest
#print axioms realization
#print axioms Rooted.Rows.old_charges
#print axioms Rooted.Rows.supported
#print axioms Rooted.Scheme.support
#print axioms Rooted.Scheme.realize_marked_ball
#print axioms Marks.mark_with
#print axioms Layout.seed
#print axioms Layout.Joined.dynamics
#print axioms Layout.spectra
#print axioms Layout.actual_table
#print axioms Layout.Seed.join
#print axioms Graph.signed_central_return
#print axioms Graph.adjoin_signed_family
#print axioms Layout.charge_law
#print axioms Graph.streams_fill
#print axioms Layout.reach_aux
#print axioms Layout.old_bound
#print axioms Layout.old_arrows
#print axioms Layout.old_vectors
example : ∃ F : Forest 4 (4-2+4*2*(2+1)), F.Threshold 2 := theorem6 (d:=4) (t:=2) (by decide) (by decide)
#print axioms Graph.clopenCoverage_iff_injection
#print axioms Graph.borelCoverage_iff_injection
#print axioms FiniteStars.integer_edge_games
#print axioms Opening.forest
example (M S : AddSubmonoid ℕ) (h : Admissible 3 M S) :
    ∃ F : Forest 3 4, F.Realizes M S := (theorem1 (by decide) M S).mpr h
example (M S : AddSubmonoid ℕ) (h : 3 ∈ M) (hs : M ≤ S) :
    ∃ F : Forest 3 4, HasInvariantProb F.G.pairs ∧ F.G.clopenSpectrum = M ∧ F.G.borelSpectrum = S :=
  (corollary5 (by decide) M S).mpr ⟨h,hs⟩
example : ∃ F : Forest 5 (5-2+5*2*(2+1)), F.Threshold 2 ∧
    (F.G.ProperlyInfinite F.G.left ↔ true = true) ∧
    (F.G.ProperlyInfinite F.G.leftᶜ ↔ true = false) :=
  theorem6_asymmetric (d := 5) (by decide) true
#print axioms Frequencies.uniform
#print axioms Rooted.FreeProbability.exists_motion
#print axioms Marks.finite_coloring
#print axioms Rooted.Scheme.lift_with
#print axioms Rooted.Scheme.charge
#print axioms rational_full_support
#print axioms Graph.reference
#print axioms Layout.Seed.identifications
#print axioms Layout.Seed.extend_copies
#print axioms NumericalExamples.word_comparison
#print axioms NumericalExamples.invariant_pair
#print axioms NumericalExamples.requires_probability
#print axioms NumericalExamples.five_seven

-- §10. The smallest threshold example and the clopen extension criterion.
example :
    ∃ F : Forest 4 (4-2+4*2*(2+1)), F.Threshold 2 ∧
      ∃ u v : F.V → Fin (4-2+4*2*(2+1)) → ℕ, F.G.Perfect u 2 ∧ F.G.Perfect v 3 ∧
        IsLocallyConstant u ∧ IsLocallyConstant v ∧
        ∃ x i, x ∈ F.G.active i ∧ (v x i : ℤ) - u x i < 0 := by
  obtain ⟨F,h⟩ := theorem6 (t := 2) (d := 4) (by decide) (by decide)
  have h₂ : 2 ∈ (F.G.clopenSpectrum : Set ℕ) := by rw [h.clopen]; exact Or.inr le_rfl
  have h₃ : 3 ∈ (F.G.clopenSpectrum : Set ℕ) := by rw [h.clopen]; exact Or.inr (by decide)
  obtain ⟨u,hu,lu⟩ := h₂
  obtain ⟨v,hv,lv⟩ := h₃
  exact ⟨F,h,u,v,hu,hv,lu,lv,(h.subtraction hu hv lu lv).2.2⟩

example {X Q : Type} [TopologicalSpace X] (μ : Set X → Q) {U : Set X} (hu : IsClopen U) :
    μ Uᶜ = μ Uᶜ := complement_value (Homeomorph.refl X) (fun _ _ => by simp) hu (by simp)

example {M : Type} [AddCommMonoid M] (p x : M) :
    SimplePart.Full p x ↔ Below x p ∧ ∃ n : ℕ, 0 < n ∧ Below p (n • x) := by
  constructor
  · rintro ⟨hx,n,hp⟩
    refine ⟨hx,n+1,Nat.succ_pos _,hp.trans ?_⟩
    rw [succ_nsmul]
    exact SimplePart.left _ _
  · rintro ⟨hx,n,_,hp⟩
    exact ⟨hx,n,hp⟩

-- Lemma A.3 at zero load, including the discarded slot.
section
open Paper2.Rooted Paper2.Rooted.Rows

example : Nonempty (StarTable 2 1 0 (fun _ : Unit => 0)) := by
  apply obstruction (fun _ : Unit => 0) (by decide) (by decide) (v := fun _ _ => 0)
  · exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp, by simp⟩
  · exact measurable_const

example : ∃ v : Fin 2 × (Unit → ℕ) → ℕ, ∀ (C : Fin 1 → Fin 2) (F : Fin 1 → Unit → ℕ),
      Function.Injective C → ∑ i, F i = 0 → ∑ i, v (C i,F i) = 0 := by
  apply diagonal_lists (fun _ : Unit => 0) (by decide : 0 < 1) (k := 0) (a := fun _ _ => 0)
  · exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp⟩
  · exact measurable_const

example (u : Fin 2 × (Unit → ℕ) → ℕ) (hu : ∀ e, u e ≤ 0) :
    ¬ ∀ (C : Fin 1 → Fin 2) (F : Fin 1 → Unit → ℕ), Function.Injective C →
        ∑ i, F i = 0 → ∑ i, u (C i,F i) = 1 := by
  intro h
  specialize h Fin.castSucc 0 (Fin.castSucc_injective _) (by simp)
  simp [fun e => Nat.eq_zero_of_le_zero (hu e)] at h

end
