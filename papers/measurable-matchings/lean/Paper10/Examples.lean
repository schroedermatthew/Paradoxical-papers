import Paper10.CliqueEquality
import Paper10.CliqueExpansion
import Paper10.FactorMatching
import Paper10.PropEleven
import Paper10.PropFourteen
import Paper10.PropTwelve
import Paper10.Rotation
import Paper10.SpectralRemarks
import Paper10.TwoCopies

/-!
# Paper 10: examples that satisfy the hypotheses

The hypotheses of the main results can be satisfied. The free group with two generators acts on the torus. Its graph `torusGraph` on the free part
is a four-regular forest, and its Laplacian has the gap `1 / 2`.

* It satisfies the hypotheses of Proposition 11, because `16 / 65 < 1 / 2` (`example_propositionEleven`).
* Replace its vertices by cliques with five vertices. The new graph satisfies (1) and (2) with `c = 1 / 2`, and its degrees are bounded. So
  Theorem A(a) applies to it (`example_theoremA`). The construction is that of Proposition 13 (`example_propositionThirteen`).
* The free group also acts on two copies of the torus, and every generator exchanges the copies. The graph satisfies (1) and (3), but (2) fails for
  every `c < 1`. These are the hypotheses of Proposition 10 (`example_propositionTen`).
* The graph of an irrational rotation satisfies the hypotheses of Proposition 12 (`example_propositionTwelve`).
* A rotation that exchanges two copies of the circle gives a graph with two measurable sides. With a path of three vertices as the finite graph
  it satisfies the hypotheses of Proposition 14 (`example_propositionFourteen`).
* The free group with two generators is not amenable (`freeGroup_not_amenable`). So the theorem on Cayley graphs applies to it.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

section Torus

/-- The free part of the torus. -/
abbrev FreeTorus : Type := freePoints (FreeGroup (Fin 2)) Torus

/-- The invariant measure on the free part. -/
noncomputable def freeTorusMeasure : Measure FreeTorus := freeRestrict (FreeGroup (Fin 2)) torusMeasure

/-- The graph that joins every point to its images under the two generators and their inverses. -/
noncomputable def torusGraph : SimpleGraph FreeTorus := actionGraph (letters (Fin 2)) FreeTorus

theorem measurable_smul_torus (g : FreeGroup (Fin 2)) : Measurable fun p : Torus => g • p := (continuous_smul_torus g).measurable

instance : StandardBorelSpace FreeTorus := (measurableSet_freePoints measurable_smul_torus).standardBorel

instance : IsProbabilityMeasure freeTorusMeasure := isProbabilityMeasure_free measurable_smul_torus torusMeasure_free

theorem freeTorus_singleton (p : FreeTorus) : freeTorusMeasure {p} = 0 := measure_singleton_free measurable_smul_torus torusMeasure_singleton p

theorem torusGraph_isGivenBy : ∃ h, IsGivenBy torusGraph freeTorusMeasure h :=
  actionGraph_isGivenBy isGenerating_letters freeAction_freePoints (measurable_smul_free measurable_smul_torus)
    (measurePreserving_smul_free measurable_smul_torus measurePreserving_torusMeasure torusMeasure_free)

theorem torusGraph_finite (p : FreeTorus) : (torusGraph.neighborSet p).Finite := actionGraph_finite isGenerating_letters freeAction_freePoints p

theorem torusGraph_deg (p : FreeTorus) : deg torusGraph p = 4 := by
  rw [torusGraph, actionGraph_deg isGenerating_letters freeAction_freePoints, card_letters, Fintype.card_fin]

theorem torusGraph_acyclic : torusGraph.IsAcyclic := acyclic_letters freeAction_freePoints

/-- The Laplacian has the gap `1 / 2`. -/
theorem torusGraph_gap : SpectralGap freeTorusMeasure torusGraph (1 / 2) := by
  have h1 := spectralGap_free measurable_smul_torus measurePreserving_torusMeasure torusMeasure_free isGenerating_letters
    fun f hf hf0 => (le_abs_self _).trans (torusMeasure_estimate f hf hf0)
  rw [card_letters, Fintype.card_fin] at h1
  rw [show (1 : ℝ) / 2 = ((2 * 2 : ℕ) : ℝ) - 7 / 2 by norm_num]
  exact h1

theorem torusGraph_expands : Expands freeTorusMeasure torusGraph (1 / 2) := by
  obtain ⟨h, hG⟩ := torusGraph_isGivenBy
  exact expands_of_gap (hG.isGraph torusGraph_finite) torusGraph_deg (by norm_num) torusGraph_gap

/-- **The hypotheses of Proposition 11 are satisfied** for `d = 4`: the graph has the bound `16 / 65` in (28), and `m₀ ≥ 1 / 2`. So a Borel
matching covers almost every vertex. -/
theorem example_propositionEleven : IsLeast {n : ℕ | Odd n ∧ 4 < n} 5 ∧ spectralBound 4 5 = 16 / 65 ∧
    1 / 2 ≤ lowest freeTorusMeasure torusGraph ∧
    ∃ m : FreeTorus → FreeTorus, IsMatching torusGraph m ∧ Measurable m ∧ ∀ᵐ x ∂freeTorusMeasure, m x ≠ x := by
  obtain ⟨h, hG⟩ := torusGraph_isGivenBy
  have hR := hG.isGraph torusGraph_finite
  have h1 : IsLeast {n : ℕ | Odd n ∧ 4 < n} 5 := ⟨⟨by decide, by norm_num⟩, fun n hn => hn.2⟩
  have h2 : spectralBound 4 5 = 16 / 65 := by norm_num [spectralBound]
  have h3 : 1 / 2 ≤ lowest freeTorusMeasure torusGraph := by
    have hne : (quotients freeTorusMeasure torusGraph).Nonempty := by
      by_contra h4
      have h5 := lt_highest hR (by norm_num) torusGraph_deg
      rw [highest, not_nonempty_iff_eq_empty.1 h4, Real.sSup_empty] at h5
      norm_num at h5
    refine le_csInf hne ?_
    rintro q ⟨f, hf, hf0, hf1, rfl⟩
    have h4 : 0 < ∫ x, f x ^ 2 ∂freeTorusMeasure := lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm hf1)
    rw [le_div_iff₀ h4]; exact torusGraph_gap f hf hf0
  exact ⟨h1, h2, h3, proposition11 hG torusGraph_finite (by norm_num) torusGraph_deg freeTorus_singleton h1 (by rw [h2]; linarith)⟩

/-- **The hypotheses of Theorem A(a) are satisfied.** There is a graph on a standard probability space, given by countably many Borel isomorphisms
that preserve the measure, with (1), a finite third moment of the degree, and (2) for `c = 1 / 2`. -/
theorem example_theoremA : ∃ (ℓ : FreeTorus → FreeTorus → Fin 4) (h : ℕ → PartialEquiv (FreeTorus × Fin 5) (FreeTorus × Fin 5)),
    IsLabeling torusGraph ℓ ∧ IsGivenBy (replace torusGraph ℓ ⊤ Fin.castSucc) (fiberMeasure (Fin 5) freeTorusMeasure) h ∧
      (∀ x, ((replace torusGraph ℓ ⊤ Fin.castSucc).neighborSet x).Finite) ∧
      (∃ c₀ > 0, Expands (fiberMeasure (Fin 5) freeTorusMeasure) (replace torusGraph ℓ ⊤ Fin.castSucc) c₀) ∧
      ∫⁻ x, (deg (replace torusGraph ℓ ⊤ Fin.castSucc) x : ℝ≥0∞) ^ 3 ∂fiberMeasure (Fin 5) freeTorusMeasure ≠ ∞ ∧
      StrictTutte (fiberMeasure (Fin 5) freeTorusMeasure) (replace torusGraph ℓ ⊤ Fin.castSucc) (1 / 2) := by
  obtain ⟨h, hG⟩ := torusGraph_isGivenBy
  have hR := hG.isGraph torusGraph_finite
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real FreeTorus
  obtain ⟨ℓ, hℓ, -⟩ := exists_labeling hR hφ.injective hφ.measurable (by norm_num) torusGraph_deg
  have hport : Injective (Fin.castSucc : Fin 4 → Fin 5) := Fin.castSucc_injective 4
  have hR' : (hG.toRel.fiber (Fin 5)).IsGraph (replace torusGraph ℓ ⊤ Fin.castSucc) := isGraph_replace hR hℓ
  obtain ⟨h', hG'⟩ := hR'.exists_isGivenBy
  refine ⟨ℓ, h', hℓ, hG', hR'.finite, ⟨_, ?_, expands_replace hR torusGraph_deg hℓ hport (by norm_num : (0 : ℝ) < 1 / 2) torusGraph_expands⟩, ?_,
    clique_strictTutte hR torusGraph_acyclic torusGraph_deg hℓ hport⟩
  · positivity
  · refine ne_top_of_le_ne_top (b := ((5 + 4 : ℕ) : ℝ≥0∞) ^ 3) (by finiteness) ?_
    calc ∫⁻ x, (deg (replace torusGraph ℓ ⊤ Fin.castSucc) x : ℝ≥0∞) ^ 3 ∂fiberMeasure (Fin 5) freeTorusMeasure
        ≤ ∫⁻ _, ((5 + 4 : ℕ) : ℝ≥0∞) ^ 3 ∂fiberMeasure (Fin 5) freeTorusMeasure := by
          refine lintegral_mono fun x => ?_
          have h1 := deg_replace_le (V := Fin 5) (ℓ := ℓ) (port := Fin.castSucc) hR torusGraph_deg x
          rw [Fintype.card_fin] at h1
          change ((deg (replace torusGraph ℓ ⊤ Fin.castSucc) x : ℕ) : ℝ≥0∞) ^ 3 ≤ ((5 + 4 : ℕ) : ℝ≥0∞) ^ 3
          gcongr
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **Proposition 13** applies to the four-regular forest on the torus. -/
theorem example_propositionThirteen : ∃ ℓ : FreeTorus → FreeTorus → Fin 4, IsLabeling torusGraph ℓ ∧
    IsLeast {c : ℝ | StrictTutte (fiberMeasure (Fin 5) freeTorusMeasure) (replace torusGraph ℓ ⊤ Fin.castSucc) c} (1 / 2) := by
  obtain ⟨h, hG⟩ := torusGraph_isGivenBy
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real FreeTorus
  obtain ⟨ℓ, hℓ, -⟩ := exists_labeling (hG.isGraph torusGraph_finite) hφ.injective hφ.measurable (by norm_num) torusGraph_deg
  exact ⟨ℓ, hℓ, (proposition13 hG torusGraph_finite torusGraph_acyclic torusGraph_deg hℓ (Fin.castSucc_injective 4)).2.1⟩

end Torus

section TwoCopies

/-- The free part of the two copies of the torus. -/
abbrev FreeTwo : Type := freePoints (FreeGroup (Fin 2)) (Torus × Bool)

/-- The invariant measure on the free part. -/
noncomputable def freeTwoMeasure : Measure FreeTwo := freeRestrict (FreeGroup (Fin 2)) twoMeasure

/-- The graph of the generators and their inverses. -/
noncomputable def twoGraph : SimpleGraph FreeTwo := actionGraph (letters (Fin 2)) FreeTwo

instance : StandardBorelSpace FreeTwo := (measurableSet_freePoints measurable_smul_two).standardBorel

instance : IsProbabilityMeasure freeTwoMeasure := isProbabilityMeasure_free measurable_smul_two twoMeasure_free

/-- **The hypotheses of Proposition 10 are satisfied.** The graph is given by countably many Borel isomorphisms that preserve a probability measure
without atoms. It satisfies (1) and (3), but (2) does not hold for any `c < 1`. -/
theorem example_propositionTen : (∃ h, IsGivenBy twoGraph freeTwoMeasure h) ∧ (∀ x, (twoGraph.neighborSet x).Finite) ∧
    (∀ x, freeTwoMeasure {x} = 0) ∧ Expands freeTwoMeasure twoGraph (1 / 2) ∧ TutteGap freeTwoMeasure twoGraph (1 / 8) ∧
    ∀ c < 1, ¬StrictTutte freeTwoMeasure twoGraph c := by
  have hG : ∃ h, IsGivenBy twoGraph freeTwoMeasure h := actionGraph_isGivenBy isGenerating_letters freeAction_freePoints
    (measurable_smul_free measurable_smul_two) (measurePreserving_smul_free measurable_smul_two measurePreserving_two twoMeasure_free)
  have hfin : ∀ x, (twoGraph.neighborSet x).Finite := actionGraph_finite isGenerating_letters freeAction_freePoints
  have hdeg : ∀ x, deg twoGraph x = 4 := fun x => by
    rw [twoGraph, actionGraph_deg isGenerating_letters freeAction_freePoints, card_letters, Fintype.card_fin]
  have h0 : ∀ x, freeTwoMeasure {x} = 0 := measure_singleton_free measurable_smul_two fun ⟨p, b⟩ => by
    rw [twoMeasure, ← singleton_prod_singleton, fiberMeasure_level, torusMeasure_singleton, mul_zero]
  obtain ⟨h, hG'⟩ := id hG
  have hR := hG'.isGraph hfin
  have hgap : SpectralGap freeTwoMeasure twoGraph (1 / 2) := by
    have h1 := spectralGap_free measurable_smul_two measurePreserving_two twoMeasure_free isGenerating_letters two_estimate
    rw [card_letters, Fintype.card_fin] at h1
    rw [show (1 : ℝ) / 2 = ((2 * 2 : ℕ) : ℝ) - 7 / 2 by norm_num]
    exact h1
  have hexp : Expands freeTwoMeasure twoGraph (1 / 2) := expands_of_gap hR hdeg (by norm_num) hgap
  have hac : twoGraph.IsAcyclic := acyclic_letters freeAction_freePoints
  refine ⟨hG, hfin, h0, hexp, ?_, ?_⟩
  · have h1 := tutteGap_of_regular hR (by norm_num) hdeg (by norm_num) hexp fun K hK hodd =>
      le_edgesOut_of_no_odd_cycle hfin hdeg (fun v p hp => absurd hp (hac p)) hK hodd
    rwa [show (1 : ℝ) / 2 / (4 : ℕ) = 1 / 8 by norm_num] at h1
  · -- every edge joins the two copies
    have hS : MeasurableSet {x : FreeTwo | (x : Torus × Bool).2 = true} :=
      measurableSet_eq_fun (measurable_snd.comp measurable_subtypeVal) measurable_const
    refine (not_strictTutte_of_two_sides hR (by norm_num) hdeg hS fun x y e => ?_).2.2
    obtain ⟨s, hs, rfl⟩ := (actionGraph_adj isGenerating_letters freeAction_freePoints).1 e
    change (x : Torus × Bool).2 = true ↔ ¬s • (x : Torus × Bool).2 = true
    rw [letter_smul_bool hs]
    cases (x : Torus × Bool).2 <;> simp

end TwoCopies

section FreeGroups

/-- The words that begin with the letter `a`. -/
def beginning (a : Fin 2 × Bool) : Set (FreeGroup (Fin 2)) := {g | g.toWord.head? = some a}

/-- **The free group with two generators is not amenable.** For each generator the words that begin with it, together with a translate of the words
that begin with its inverse, cover the group. -/
theorem freeGroup_not_amenable : ¬Amenable (FreeGroup (Fin 2)) := by
  rintro ⟨m, h1, h2, h3⟩
  have hmono : ∀ {s t : Set (FreeGroup (Fin 2))}, s ⊆ t → m s ≤ m t := fun {s t} h => by
    have h4 := h2 s (t \ s) disjoint_sdiff_self_right
    rw [union_sdiff_cancel h] at h4
    rw [h4]; exact le_self_add
  -- one generator
  have key : ∀ i : Fin 2, 1 ≤ m (beginning (i, true)) + m (beginning (i, false)) := fun i => by
    have h4 := h2 (beginning (i, true)) (beginning (i, true))ᶜ disjoint_compl_right
    rw [union_compl_self, h1] at h4
    rw [h4]
    gcongr
    rw [← h3 (FreeGroup.mk [(i, true)]) (beginning (i, false))]
    refine hmono fun g hg => ⟨FreeGroup.mk [(i, false)] * g, ?_, ?_⟩
    · change (FreeGroup.mk [(i, false)] * g).toWord.head? = some (i, false)
      rw [FreeGroup.toWord_mk_mul_eq, ite_eq_right (show ¬g.toWord.head? = some (i, !false) from hg)]
      rfl
    · change FreeGroup.mk [(i, true)] * (FreeGroup.mk [(i, false)] * g) = g
      rw [← mul_assoc, show FreeGroup.mk [(i, true)] * FreeGroup.mk [(i, false)] = 1 from mul_inv_cancel (FreeGroup.of i), one_mul]
  have hd : ∀ {a b : Fin 2 × Bool}, a ≠ b → Disjoint (beginning a) (beginning b) := fun hab =>
    Set.disjoint_left.2 fun g ha hb => hab (Option.some.inj (ha.symm.trans hb))
  have h4 : m (beginning (0, true) ∪ beginning (0, false) ∪ (beginning (1, true) ∪ beginning (1, false))) ≤ 1 := h1 ▸ hmono (subset_univ _)
  rw [h2 _ _ (((hd (by decide)).union_right (hd (by decide))).union_left ((hd (by decide)).union_right (hd (by decide)))),
    h2 _ _ (hd (by decide)), h2 _ _ (hd (by decide))] at h4
  have h5 := (add_le_add (key 0) (key 1)).trans h4
  norm_num at h5

end FreeGroups

section Rotations

variable {α : ℝ}

/-- **The hypotheses of Proposition 12 are satisfied** by the squares of an irrational rotation, with `d = 4` and `c = 1 / 2`. So there is a
nonzero square integrable symmetric edge function with zero sum at almost every vertex, but no Borel matching covers almost every vertex. -/
theorem example_propositionTwelve (hα : Irrational α) : ∃ g : UnitAddCircle × UnitAddCircle → ℝ, Measurable g ∧ (∀ x y, g (x, y) = g (y, x)) ∧
    ∫⁻ x, ∑' y : (powerGraph (rotation α) 2).neighborSet x, ENNReal.ofReal (g (x, y) ^ 2) ≠ ∞ ∧
    ∫⁻ x, ∑' y : (powerGraph (rotation α) 2).neighborSet x, ENNReal.ofReal (g (x, y) ^ 2) ≠ 0 ∧
    ∀ᵐ x, sumAt (powerGraph (rotation α) 2) g x = 0 := by
  have hT := measurePreserving_rotation α
  have ha := aperiodic_rotation hα
  exact ((proposition12 (powerGraph_isGivenBy (r := 2) hT ha two_pos) (powerGraph_finite ha) (d := 2 * 2) (by norm_num) (powerGraph_deg ha)).2
    (1 / 2) (by norm_num) (by exact_mod_cast powerGraph_strictTutte hT ha (r := 2) two_pos)).2.2

/-- The exchange of the two copies. -/
def notEquiv : Bool ≃ᵐ Bool where
  toEquiv := Equiv.swap true false
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

theorem notEquiv_apply (b : Bool) : notEquiv b = !b := by cases b <;> rfl

/-- The rotation by `α` that also exchanges two copies of the circle. -/
noncomputable def twoRotation (α : ℝ) : (UnitAddCircle × Bool) ≃ᵐ (UnitAddCircle × Bool) := (rotation α).prodCongr notEquiv

theorem iterate_twoRotation (n : ℕ) (q : UnitAddCircle × Bool) : ((twoRotation α)^[n] q).1 = (rotation α)^[n] q.1 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl

theorem measurePreserving_twoRotation (α : ℝ) :
    MeasurePreserving (twoRotation α) (fiberMeasure Bool volume) (fiberMeasure Bool volume) := by
  have h1 : MeasurePreserving notEquiv (uniform Bool) (uniform Bool) := by
    refine ⟨notEquiv.measurable, Measure.ext fun B _ => ?_⟩
    rw [notEquiv.map_apply, uniform, _root_.smul_apply, _root_.smul_apply, Measure.count_apply (Set.toFinite _).measurableSet,
      Measure.count_apply (Set.toFinite _).measurableSet]
    have h2 : notEquiv ⁻¹' B = notEquiv '' B := by
      ext b
      constructor
      · intro h; exact ⟨notEquiv b, h, by rw [notEquiv_apply, notEquiv_apply, Bool.not_not]⟩
      · rintro ⟨c, hc, rfl⟩; rw [mem_preimage, notEquiv_apply, notEquiv_apply, Bool.not_not]; exact hc
    rw [h2, notEquiv.injective.encard_image]
  exact (measurePreserving_rotation α).prod h1

/-- The path with three vertices. Its ends are the ports. -/
def pathThree : SimpleGraph (Fin 3) where
  Adj a b := (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem pathThree_matchings : ∀ m : Fin 3 → Fin 3, (∀ v, m (m v) = v) → (∀ v, m v ≠ v → (v = 1 ∧ m v ≠ 1) ∨ (v ≠ 1 ∧ m v = 1)) → m 1 ≠ 1 →
    (Finset.univ.filter fun i : Fin 2 => m (![0, 2] i) = ![0, 2] i).card = 1 := by decide

/-- **The hypotheses of Proposition 14 are satisfied** by the graph of a rotation that exchanges two copies of the circle, with `d = 2`, and by a
path with three vertices, whose two ends are the ports. Every matching that covers the middle vertex leaves one port uncovered. -/
theorem example_propositionFourteen (hα : Irrational α) : ∃ ℓ : UnitAddCircle × Bool → UnitAddCircle × Bool → Fin 2,
    IsLabeling (powerGraph (twoRotation α) 1) ℓ ∧ ∀ c < 1,
      ¬StrictTutte (fiberMeasure (Fin 3) (fiberMeasure Bool volume)) (replace (powerGraph (twoRotation α) 1) ℓ pathThree ![0, 2]) c := by
  have hT := measurePreserving_twoRotation α
  have ha : Aperiodic (twoRotation α) := fun q n hn h =>
    aperiodic_rotation hα q.1 n hn (by rw [← iterate_twoRotation, h])
  have hG := powerGraph_isGivenBy (r := 1) hT ha one_pos
  have hfin := powerGraph_finite (r := 1) ha
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real (UnitAddCircle × Bool)
  obtain ⟨ℓ, hℓ, -⟩ := exists_labeling (hG.isGraph hfin) hφ.injective hφ.measurable (d := 2) two_pos (powerGraph_deg ha)
  have hport : Injective (![0, 2] : Fin 2 → Fin 3) := by decide
  have hrange : ∀ v : Fin 3, v ∉ range (![0, 2] : Fin 2 → Fin 3) ↔ v = 1 := by
    simp only [mem_range]; decide
  -- the two sides
  have hsides : ∀ x y, (powerGraph (twoRotation α) 1).Adj x y → (x ∈ {q : UnitAddCircle × Bool | q.2 = true} ↔ y ∉ {q | q.2 = true}) := by
    intro x y e
    obtain ⟨k, h0, h1, h2⟩ := (powerGraph_adj ha).1 e
    have key : ∀ x y : UnitAddCircle × Bool, twoRotation α x = y → (x.2 = true ↔ ¬y.2 = true) := by
      rintro x _ rfl
      change x.2 = true ↔ ¬notEquiv x.2 = true
      rw [notEquiv_apply]; cases x.2 <;> simp
    have h3 : k = 1 ∨ k = -1 := by rw [abs_le] at h1; push_cast at h1; omega
    rcases h3 with rfl | rfl
    · exact key x y (by rwa [power_one] at h2)
    · have h4 := key y x (by rw [power_eq_iff, neg_neg, power_one] at h2; exact h2)
      change x.2 = true ↔ ¬y.2 = true
      tauto
  refine ⟨ℓ, hℓ, (proposition14 hG hfin two_pos (powerGraph_deg ha) (measurableSet_eq_fun measurable_snd measurable_const) hsides hℓ hport
    (r := 1) ⟨Equiv.swap 0 1, ⟨by decide, ?_⟩, fun v hv => ?_⟩ fun m hm hmP => ?_).2.2⟩
  · change ∀ v : Fin 3, Equiv.swap 0 1 v ≠ v → (v = 1 ∧ Equiv.swap 0 1 v ≠ 1) ∨ (v ≠ 1 ∧ Equiv.swap 0 1 v = 1)
    decide
  · rw [(hrange v).1 hv]; decide
  · have h1 := pathThree_matchings m hm.invol hm.adj (hmP 1 ((hrange 1).2 rfl))
    refine Eq.trans ?_ h1
    rw [← ncard_coe_finset]
    congr 1
    ext i; simp

end Rotations

end Paper10
