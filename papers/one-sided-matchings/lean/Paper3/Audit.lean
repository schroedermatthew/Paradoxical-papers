import Paper3.Basic
import Paper3.IntroFacts
import Paper3.Loads
import Paper3.CantorBernstein
import Paper3.Necessity
import Paper3.MarkSpace
import Paper3.BorelDeterminacy
import Paper3.TableElimination
import Paper3.TreeSpace
import Paper3.FiniteObs
import Paper3.NonrigidChoice
import Paper3.EdgeGames
import Paper3.Prop4
import Paper3.PartialForests
import Paper3.MinimalCenter
import Paper3.TreeMarkov
import Paper3.BaireCompletion
import Paper3.Charges
import Paper3.AssemblyBase
import Paper3.Assembly
import Paper3.Theorem1
import Paper3.Words
import Paper3.InvariantProb
import Paper3.Examples
import Paper3.Martin
import Paper3.FurtherExamples
import Paper3.CommonForest

/-!
# Audit of Paper 3 Lean 4 Formalization

Verifies:
1. Non-vacuity of the admissibility predicates (`AdmissibleFive`, `AdmissibleFiveWeak`,
   `AdmissibleThree`) and exact signature of Martin's Borel determinacy theorem
   `Paper3.GaleStewart.BorelDeterminacy`.
2. `#print axioms` on every numbered theorem, lemma, proposition, corollary, and concrete
   realization in Paper 3, confirming all proofs rest strictly on Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.
-/

namespace Paper3
namespace Audit

/-! ### 1. Non-vacuity & statement checks -/

/-- `AdmissibleFive` is inhabited (e.g., by the Figure 1 and §10.3 spectra). -/
example : AdmissibleFive 3 (Examples.mulMonoid 3) (Examples.threshMonoid 3) (Examples.threshMonoid 2) ⊤ ⊤ :=
  Examples.fig1_admissible

example : AdmissibleFive 3 (Examples.mulMonoid 3) (Examples.gen3 7) (Examples.gen3 8)
    (Examples.gen3 4) (Examples.gen3 5) :=
  Examples.six_spectra_admissible

/-- `AdmissibleFiveWeak` is inhabited (including by non-cofinite monoids such as `3ℕ₀`). -/
example : AdmissibleFiveWeak 3 (Examples.mulMonoid 3) (Examples.mulMonoid 3)
    (Examples.mulMonoid 3) (Examples.mulMonoid 3) (Examples.mulMonoid 3) :=
  { d_mem := dvd_refl 3
    m_le_u0 := le_rfl
    m_le_u1 := le_rfl
    u0_le_t0 := le_rfl
    u1_le_t1 := le_rfl
    comp_u0 := fun _ h => dvd_mul_of_dvd_right h 2
    comp_u1 := fun _ h => dvd_mul_of_dvd_right h 2
    comp_t0 := fun _ h => dvd_mul_of_dvd_right h 2
    comp_t1 := fun _ h => dvd_mul_of_dvd_right h 2 }

/-- `AdmissibleThree` is inhabited (e.g., `M = 3ℕ₀`, `U = {0} ∪ [3, ∞)`, `S = ℕ₀`). -/
example : AdmissibleThree 3 (Examples.mulMonoid 3) (Examples.threshMonoid 3) ⊤ := by
  simpa using corollary3_necessary Examples.fig1_admissible

/-- Exact statement check for Martin's Borel determinacy theorem [Mar75] on Baire space `ℕ → ℕ`. -/
example : GaleStewart.BorelDeterminacy ↔
    ∀ (A : Set (ℕ → ℕ)), @MeasurableSet (ℕ → ℕ) (borel (ℕ → ℕ)) A →
      (∃ σ : GaleStewart.First ℕ, ∀ b : ℕ → ℕ, GaleStewart.interleave (GaleStewart.againstSecond σ b) b ∈ A) ∨
      (∃ τ : GaleStewart.Second ℕ, ∀ a : ℕ → ℕ, GaleStewart.interleave a (GaleStewart.againstFirst τ a) ∉ A) :=
  Iff.rfl

example : GaleStewart.BorelDeterminacy := GaleStewart.martin

section
open ColorGraph BaireCompletion Classical

/-- §1.1. Check the four opening assertions and the empty matching on one forest. -/
theorem figure_one_boundary :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      4 ∈ G.clopenSide false ∧ 4 ∈ G.clopenSide true ∧ 4 ∉ G.clopenPerfect ∧
      3 ∈ G.clopenPerfect ∧ 1 ∈ G.borelPerfect ∧ 1 ∈ G.bairePerfect ∧
      1 ∉ G.clopenSide false ∧
      1 ∉ G.clopenSide true ∧ 2 ∉ G.clopenSide false ∧ 2 ∈ G.clopenSide true ∧
      0 ∈ G.clopenPerfect := by
  obtain ⟨V, t, m, b, G, hc, hf, hr, hm, hn, p, u, v, _, _, h, h'⟩ := Examples.figure_one_rows
  refine ⟨V, t, m, b, G, hc, hf, hr, hm, hn, ?_⟩
  rw [u, v, p, h, h']
  norm_num

/-- §2.1. Zero copies and zero capacity give the same empty matching for all regularities. -/
example {V I : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    [Fintype I] (G : ColorGraph V I) (hC : IsCantor V) {d : ℕ} (hd : 3 ≤ d)
    (hr : G.Regular d) (s : Bool) :
    ∃ f : Inst V I 0, G.CoversSide (!s) 0 f ∧ (∀ x i, loadOfInst f x i ≤ 0) ∧
      IsLocallyConstant f ∧ IsBorelMap f ∧ BaireOne f := by
  let emptyInst : Inst V I 0 := fun _ _ => none
  have hm : G.CoversSide s 0 emptyInst :=
    ⟨fun _ r => Fin.elim0 r, fun _ r => Fin.elim0 r⟩
  have hl : IsLocallyConstant emptyInst := IsLocallyConstant.const _
  have h := G.lemma2 hC hd hr hm (loadOfInst_le emptyInst)
  simp only [mul_zero, Nat.sub_zero] at h
  obtain ⟨_, f, hcov, hbound, hc, hb, hba⟩ := h
  exact ⟨f, hcov, hbound, hc hl, hb (.of_lc hl), hba (.of_lc hl)⟩

/-- §6.1. After the transfers the terminal level in degree three has mass three for m = 1. -/
example : (∑ L : Charges.OrdList 3 (![4, 5] : Fin 2 → ℕ) (![2] : Fin 1 → ℕ) (![3] : Fin 1 → ℕ) Unit,
    Charges.fullPlusDeficitWeight le_rfl false (2 : Fin (2 * 1 + 1)) L) = 3 := by
  rw [Charges.fullPlusDeficitWeight_total]
  norm_num [Charges.levelMass]

/-- Appendix B.1 applies in particular to rational-valued charges. -/
example {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Fintype ι]
    (hBasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    (M : ι → NamedMatching X) (hFor : IsForestFamily M)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (hCA : IsCantor A.1) (hCB : IsCantor B.1)
    (μA : ClopenCharge A.1 ℚ) (μB : ClopenCharge B.1 ℚ)
    (hμA : μA.Filling) (hμB : μB.Filling) (htot : μA.total = μB.total) :
    ∃ f : A.1 ≃ₜ B.1, μA.Preserves μB f ∧ IsForestFamily (extendM M A B hAB f) :=
  lemmaB1 hBasis M hFor A B hAB hCA hCB μA μB hμA hμB htot

end

/-- §1.3. The grid `ℤ²` with the parity of the coordinate sum as its sides. The first generator pairs
the even points with the odd ones. -/
example : ∃ f : {x : ℤ × ℤ // decide ((x.1 + x.2) % 2 = 1) = false} ≃ₜ
      {x : ℤ × ℤ // decide ((x.1 + x.2) % 2 = 1) = true},
    ∀ x, (f x).val = (x.val.1 + 1, x.val.2) := by
  obtain ⟨f, hf, _⟩ := grid_translation (fun x : ℤ × ℤ => decide ((x.1 + x.2) % 2 = 1))
    (Homeomorph.addRight (1, 0)) fun x => by
      rw [Bool.eq_not, ne_eq, decide_eq_decide]
      simp only [Homeomorph.coe_addRight, Prod.fst_add, Prod.snd_add]
      omega
  exact ⟨f, fun x => by rw [hf]; simp [Prod.ext_iff]⟩

/-- §9.2. The complete bipartite graph on three and three vertices is minimal and 3-regular, and the
counting measure is invariant. So the hypotheses of `clopenSide_eq_clopenPerfect_of_minimal` can be
satisfied. -/
example : ∃ G : ColorGraph (Bool × Fin 3) (Fin 3),
    G.Regular 3 ∧ G.Minimal ∧ G.HasInvariantProb := by
  let turn (i : Fin 3) (x : Bool × Fin 3) : Bool × Fin 3 :=
    (!x.1, if x.1 then x.2 - i else x.2 + i)
  have invol : ∀ i x, turn i (turn i x) = x := by decide
  let G : ColorGraph (Bool × Fin 3) (Fin 3) :=
    { side := Prod.fst
      side_lc := .of_discrete _
      active := fun _ => Set.univ
      active_clopen := fun _ => isClopen_univ
      turn := fun i =>
        { toFun := turn i
          invFun := turn i
          left_inv := invol i
          right_inv := invol i
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
      invol := invol
      stays := fun _ _ _ => trivial
      changes := fun _ _ _ => rfl
      unique := fun x i j _ _ h => (by decide : ∀ x i j, turn i x = turn j x → i = j) x i j h }
  have step : ∀ x y : Bool × Fin 3, x.1 ≠ y.1 → G.toSimpleGraph.Reachable x y := fun x y h => by
    obtain ⟨i, hi⟩ := (by decide : ∀ x y : Bool × Fin 3, x.1 ≠ y.1 → ∃ i, turn i x = y) x y h
    exact SimpleGraph.Adj.reachable ⟨i, trivial, hi⟩
  refine ⟨G, fun x => by simp [G], fun x => ?_, ⟨{
    val := fun U => (U.ncard : ℝ) / 6
    nonneg := fun U _ => by positivity
    univ_one := by simp [Set.ncard_univ]
    add_disjoint := fun U W _ _ h => by rw [Set.ncard_union_eq h]; push_cast; ring
    inv := fun i U _ _ => by rw [Set.ncard_image_of_injective U (G.turn i).injective] }⟩⟩
  rw [show {y | G.toSimpleGraph.Reachable x y} = Set.univ from Set.eq_univ_of_forall fun y => ?_]
  · exact dense_univ
  · by_cases h : x.1 = y.1
    · exact (step x (!x.1, 0) (by simp)).trans (step _ y (by simp [h]))
    · exact step x y h

/-! ### 2. Axiom audit (`#print axioms`) on all main results of Paper 3 -/

#print axioms Paper3.ColorGraph.ofClopenEquivs_toClopenEquivs
#print axioms Paper3.ColorGraph.CoversSide.ofInj
#print axioms Paper3.ColorGraph.IsPerfect.ofBij
#print axioms Paper3.ColorGraph.forest_expansion
#print axioms Paper3.ColorGraph.forest_expansion_copies
#print axioms Paper3.ColorGraph.neighbors_copies
#print axioms Paper3.ColorGraph.card_neighbors_copies
#print axioms Paper3.ColorGraph.forest_expansion_lifted
#print axioms Paper3.marks_obstruction
#print axioms Paper3.grid_translation
#print axioms Paper3.ColorGraph.grid_clopenPerfect
#print axioms Paper3.Examples.expansion_does_not_suffice
#print axioms Paper3.Examples.admissibleFive_same_S
#print axioms Paper3.Examples.admissibleFive_same_sides
#print axioms Paper3.ColorGraph.le_mul_of_coversLoad
#print axioms Paper3.ColorGraph.lemma2

#print axioms Paper3.ColorGraph.lemma2_complement_clopen
#print axioms Paper3.ColorGraph.lemma2_complement_borel
#print axioms Paper3.ColorGraph.lemma2_complement_borel_bounded
#print axioms Paper3.ColorGraph.lemma2_complement_baire_bounded
#print axioms Paper3.ColorGraph.isPerfect_cbInst
#print axioms Paper3.ColorGraph.borelPerfect_eq_inter
#print axioms Paper3.ColorGraph.isOpen_cbSet
#print axioms Paper3.ColorGraph.isLocallyConstant_cbInst
#print axioms Paper3.Examples.figure_one_open_not_closed
#print axioms Paper3.ColorGraph.theorem1_necessary
#print axioms Paper3.ColorGraph.theorem8_necessary
#print axioms Paper3.corollary3_necessary
#print axioms Paper3.corollary3_lift

#print axioms Paper3.Prop4.proposition4
#print axioms Paper3.BlockTreeSpec.lemma5_finite_observations
#print axioms Paper3.BlockTreeSpec.lemma5_general
#print axioms Paper3.PartialForests.exists_generator_decomp
#print axioms Paper3.PartialForests.exists_pos_clopen_load_T_of_generators
#print axioms Paper3.PartialForests.exists_pos_clopen_load_U_of_generators
#print axioms Paper3.PartialForests.lemma6_source_test_T
#print axioms Paper3.PartialForests.lemma6_source_test_U

#print axioms Paper3.GaleStewart.martin
#print axioms Paper3.GaleStewart.borelDeterminacy_of_countable
#print axioms Paper3.TreeSpec.lemmaA1_nonrigid_choice
#print axioms Paper3.TreeSpec.nonrigid_ray_eventually_periodic
#print axioms Paper3.TreeSpec.lemmaA2_mark_rigid
#print axioms Paper3.TreeSpec.isClosed_oneBit
#print axioms Paper3.TreeSpec.fullTurn_mem_oneBit
#print axioms Paper3.TreeSpec.signed_score_borel
#print axioms Paper3.TreeSpec.lemmaA3_integer
#print axioms Paper3.TreeSpec.lemmaA3
#print axioms Paper3.TreeSpec.lemmaA3_edge_games

#print axioms Paper3.BaireCompletion.lemmaB1_add_matching
#print axioms Paper3.BaireCompletion.lemmaB1
#print axioms Paper3.Assembly.lemmaB1_add_many
#print axioms Paper3.MinimalCenter.exists_minimal_center_space
#print axioms Paper3.Charges.unifFullWeight_total
#print axioms Paper3.Charges.transferDelta_total
#print axioms Paper3.Charges.transferStage_total
#print axioms Paper3.Charges.transferStage_bound
#print axioms Paper3.Charges.fullPlusDeficitWeight_total
#print axioms Paper3.Charges.exists_pos_invariant_charge_T
#print axioms Paper3.Charges.exists_filling_partial_charges
#print axioms Paper3.Assembly.exists_assembledForest

#print axioms Paper3.Theorem1.theorem1_sufficient
#print axioms Paper3.Theorem1.theorem1
#print axioms Paper3.Words.proposition7
#print axioms Paper3.theorem1_with_words

#print axioms Paper3.InvariantProb.theorem8_sufficient
#print axioms Paper3.InvariantProb.theorem8
#print axioms Paper3.InvariantProb.isPerfect_of_coversSide_of_fullSupport
#print axioms Paper3.InvariantProb.clopenSide_eq_clopenPerfect_of_fullSupport
#print axioms Paper3.InvariantProb.hasFullSupportInvariantProb_of_minimal
#print axioms Paper3.InvariantProb.clopenSide_eq_clopenPerfect_of_minimal
#print axioms Paper3.InvariantProb.corollary9

#print axioms Paper3.Examples.example_fig1
#print axioms Paper3.Examples.corollary3_sufficient
#print axioms Paper3.Examples.corollary3
#print axioms Paper3.Examples.rev34_divisibility
#print axioms Paper3.Examples.rev34_cubic_M
#print axioms Paper3.Examples.rev34_13_11_realized
#print axioms Paper3.Examples.rev34_threshold_realized
#print axioms Paper3.Examples.rev34_arbitrary_conductor
#print axioms Paper3.Examples.rev34_residueTable_realized
#print axioms Paper3.Examples.exists_first_mod3
#print axioms Paper3.Examples.corollary10_sufficient
#print axioms Paper3.Examples.corollary10
#print axioms Paper3.Examples.cubic_seven_five_vs_ten_five
#print axioms Paper3.Examples.cubic_four_works_cases
#print axioms Paper3.Examples.six_spectra_cubic_forest

#print axioms Paper3.Examples.three_colors
#print axioms Paper3.Examples.figure_one_rows
#print axioms Paper3.Audit.figure_one_boundary
#print axioms Paper3.Examples.first_nonmultiple
#print axioms Paper3.Examples.cubic_four_fails
#print axioms Paper3.Examples.cubic_seven_eight
#print axioms Paper3.Examples.six_residue_pairs
#print axioms Paper3.Examples.cubic_signed_weights_iff
#print axioms Paper3.Examples.first_positive_le_d
#print axioms Paper3.Examples.example_sec21_complement
#print axioms Paper3.Examples.example_sec21_trim
#print axioms Paper3.Examples.figure_two_eval
#print axioms Paper3.Examples.figure_two_join
#print axioms Paper3.Examples.figure_two_cycle_orbit
#print axioms Paper3.Examples.example_fig1_partial_generators
#print axioms Paper3.Examples.figure_one_generators
#print axioms Paper3.Examples.example_fig1_positive_generators
#print axioms Paper3.Examples.example_sec51_surplus
#print axioms Paper3.Examples.example_fig4_transfer

end Audit
end Paper3
