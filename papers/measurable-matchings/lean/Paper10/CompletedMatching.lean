import Paper10.Completion
import Paper10.PropThree
import Paper10.PropSeven

/-!
# Paper 10. Matchings measurable for the completion (Sections 3, 6 and 7)

For Proposition 3, a Borel matching that agrees almost everywhere with the given matching covers the same mass.
For Propositions 7 and 8 we also need to control individual paths. We isolate an invariant null set on which
the partner map may fail to be Borel. Every augmenting path in the remaining graph works for the original matching,
and outside the null set the search reaches exactly the same vertices at every length.
-/

namespace Paper10

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : SimpleGraph X} {h : ℕ → PartialEquiv X X} {m : X → X}

/-- **Proposition 3.** For the powers of an aperiodic map the least constant in (2) over all sets measurable
for the completion is `1 / r`. If the square of the map is ergodic, no matching measurable for the completion
covers almost every vertex. -/
theorem proposition3_completed [StandardBorelSpace X] [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {r : ℕ}
    (hT : MeasurePreserving T μ μ) (h : Aperiodic T) (hr : 2 ≤ r) :
    IsLeast {c : ℝ | ∀ A, NullMeasurableSet A μ → (omega μ (powerGraph T r) A).toReal ≤ c * μ.real A} (1 / r) ∧
      (Ergodic (T ∘ T) μ → ¬∃ m : X → X, IsMatching (powerGraph T r) m ∧ NullMeasurable m μ ∧ ∀ᵐ x ∂μ, m x ≠ x) := by
  have hG := (powerGraph_isGivenBy hT h (show 0 < r by omega)).isGraph (powerGraph_finite h)
  obtain ⟨hleast, hno⟩ := proposition3 hT h hr
  refine ⟨⟨(strictTutte_iff hG).1 hleast.1, fun _ hc => hleast.2 ((strictTutte_iff hG).2 hc)⟩, ?_⟩
  rintro herg ⟨m, hm, hmm, hcov⟩
  obtain ⟨m', hm', hmm', heq⟩ := exists_borel_matching hG hm hmm.aemeasurable
  apply hno herg
  refine ⟨m', hm', hmm', ?_⟩
  filter_upwards [heq, hcov] with x hx hcx using hx ▸ hcx

section

variable {Z : Set X}

/-- Outside an invariant Borel null set, the original partner map agrees with a Borel map. Inside the set
we leave every vertex unmatched. This preserves the measure of the set of unmatched vertices. -/
private theorem exists_borel_cutOff [StandardBorelSpace X] (hG : IsGivenBy G μ h) (hmm : NullMeasurable m μ) :
    ∃ Z, MeasurableSet Z ∧ μ Z = 0 ∧ (∀ x y, hG.toRel.r x y → x ∈ Z → y ∈ Z) ∧
      Measurable (cutOff Z m) ∧ μ.real {x | cutOff Z m x = x} = μ.real {x | m x = x} := by
  obtain ⟨g, hg, heq⟩ := hmm.aemeasurable
  obtain ⟨Z, hZm, hZ0, hZ, he⟩ := hG.toRel.exists_null heq
  have hmg : cutOff Z m = cutOff Z g := by
    funext x
    by_cases hx : x ∈ Z
    · rw [cutOff_of_mem hx, cutOff_of_mem hx]
    · rw [cutOff_of_notMem hx, cutOff_of_notMem hx, he x hx]
  refine ⟨Z, hZm, hZ0, hZ, hmg ▸ measurable_cutOff hZm hg, measureReal_congr ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
  simp only [cutOff_of_notMem hx]

/-- Restrict the original maps to the complement of an invariant Borel set. -/
private theorem isGivenBy_del (hG : IsGivenBy G μ h) (hZm : MeasurableSet Z)
    (hZ : ∀ x y, hG.toRel.r x y → x ∈ Z → y ∈ Z) :
    IsGivenBy (del G Z) μ (fun i => (h i).restr Zᶜ) where
  iso i := (hG.iso i).restr hZm.compl
  adj_iff x y := by
    constructor
    · rintro ⟨e, hx, hy⟩
      obtain ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩ := (hG.adj_iff x y).1 e
      · exact ⟨i, .inl ⟨⟨hi, hx⟩, he⟩⟩
      · exact ⟨i, .inr ⟨⟨hi, hy⟩, he⟩⟩
    · rintro ⟨i, ⟨⟨hi, hx⟩, he⟩ | ⟨⟨hi, hy⟩, he⟩⟩
      · have e := (hG.adj_iff x y).2 ⟨i, .inl ⟨hi, he⟩⟩
        exact ⟨e, hx, fun hy => hx (hZ y x e.symm.reachable hy)⟩
      · have e := (hG.adj_iff x y).2 ⟨i, .inr ⟨hi, he⟩⟩
        exact ⟨e, fun hx => hy (hZ x y e.reachable hx), hy⟩

omit [MeasurableSpace X] in
private theorem deg_del_le (hfin : ∀ x, (G.neighborSet x).Finite) (x : X) : deg (del G Z) x ≤ deg G x :=
  ncard_le_ncard (fun _ e => e.1) (hfin x)

private theorem lintegral_deg_del_ne_top (hfin : ∀ x, (G.neighborSet x).Finite) (hint : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞) :
    ∫⁻ x, (deg (del G Z) x : ℝ≥0∞) ∂μ ≠ ∞ :=
  ne_top_of_le_ne_top hint (lintegral_mono fun x => Nat.cast_le.2 (deg_del_le hfin x))

/-- Every augmenting path has positive length, so it avoids all the isolated vertices. -/
private theorem augmenting_of_cutOff {p : ℕ → X} {a : ℕ} (hp : IsAugmenting (del G Z) (cutOff Z m) p a) :
    IsAugmenting G m p a := by
  obtain ⟨hpath, havoid⟩ := hp.path.of_cutOff hp.odd.pos
  refine ⟨hpath, hp.odd, ?_, ?_⟩
  · exact (cutOff_of_notMem (havoid 0 (Nat.zero_le _))).symm.trans hp.left
  · exact (cutOff_of_notMem (havoid a le_rfl)).symm.trans hp.right

/-- At a point outside the deleted components, reachability from an unmatched point is unchanged at
every length, including length zero. -/
private theorem free_reach_del_iff {R : MPRel μ} (hG : R.IsGraph G) (hZ : ∀ x y, R.r x y → x ∈ Z → y ∈ Z)
    {x : X} (hx : x ∉ Z) (a : ℕ) :
    (∃ u ∈ Free m univ, Reach G m univ a u x) ↔
      (∃ u ∈ Free (cutOff Z m) univ, Reach (del G Z) (cutOff Z m) univ a u x) := by
  rw [free_univ, free_univ]
  constructor
  · rintro ⟨u, hu, p, hp, rfl, hend⟩
    have havoid : ∀ i ≤ a, p i ∉ Z := fun i hi h =>
      hx (hZ _ _ (R.trans (R.symm (hp.rel hG hi)) (hend ▸ hp.rel hG (le_refl a))) h)
    exact ⟨_, (cutOff_of_notMem (havoid 0 (Nat.zero_le _))).trans hu, p, hp.cutOff havoid, rfl, hend⟩
  · rintro ⟨u, hu, p, hp, rfl, hend⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h0 : p 0 ∉ Z := hend ▸ hx
      exact ⟨p 0, (cutOff_of_notMem h0).symm.trans hu, reach_zero.2 ⟨mem_univ _, hend⟩⟩
    obtain ⟨hpath, havoid⟩ := hp.of_cutOff ha
    exact ⟨_, (cutOff_of_notMem (havoid 0 (Nat.zero_le _))).symm.trans hu, p, hpath, rfl, hend⟩

end

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- **Proposition 7.** A matching measurable for the completion satisfies the growth bound (18) when
there is no augmenting path of length at most `2 * (n + τ) - 1`. -/
theorem proposition7_completed (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hint : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞)
    {c₀ c : ℝ} (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1) (h2 : StrictTutte μ G c) (hm : IsMatching G m)
    (hmm : NullMeasurable m μ) {J n l τ : ℕ} (hJ : (2 ^ J)⁻¹ ≤ μ.real {x | m x = x})
    (hl : l = 1 + ⌊constOne c c₀ * ∑ j ∈ Finset.range (J + 2), avg μ (cost G) j ^ 2⌋₊) (hτ : τ = 2 * l + 1)
    (hno : ∀ p a, IsAugmenting G m p a → 2 * (n + τ) < a + 1) :
    (1 - c) * μ.real (Tail G m univ n) / 32 ≤
      μ.real (reached G m (n + τ) \ reached G m n) + μ.real (Dbl G m univ (n + τ) \ Dbl G m univ n) := by
  obtain ⟨Z, hZm, hZ0, hZ, hcut, hu⟩ := exists_borel_cutOff hG hmm
  have hR := hG.isGraph hfin
  have havg := avg_congr (cost_del hR hZ hZ0)
  -- Deleting edges in the exceptional components cannot introduce short augmenting paths.
  have hmain := proposition7 (isGivenBy_del hG hZm hZ) (hR.del hZm).finite (lintegral_deg_del_ne_top hfin hint)
    hc₀ (h1.del hR hZ hZ0) hc0 hc1 (h2.del hR hZ hZ0 hZm) (hm.cutOff hR hZ) hcut (hJ.trans_eq hu.symm)
    (by rw [havg]; exact hl) hτ (fun p a hp => hno p a (augmenting_of_cutOff hp))
  -- Transfer the measures of the three search sets back to the original graph.
  have hae := measure_eq_zero_iff_ae_notMem.1 hZ0
  have ht : μ.real (Tail G m univ n) = μ.real (Tail (del G Z) (cutOff Z m) univ n) := by
    apply measureReal_congr
    filter_upwards [hae] with x hx
    simp only [Tail, Ev, Od, mem_sdiff, mem_ofPred_eq, free_reach_del_iff hR hZ hx]
  have hr : ∀ k, μ.real (reached G m k \ reached G m n) =
      μ.real (reached (del G Z) (cutOff Z m) k \ reached (del G Z) (cutOff Z m) n) := by
    intro k
    apply measureReal_congr
    filter_upwards [hae] with x hx
    simp only [reached, Ev, Od, mem_sdiff, mem_union, mem_ofPred_eq, free_reach_del_iff hR hZ hx]
  have hb : ∀ k, μ.real (Dbl G m univ k \ Dbl G m univ n) =
      μ.real (Dbl (del G Z) (cutOff Z m) univ k \ Dbl (del G Z) (cutOff Z m) univ n) := by
    intro k
    apply measureReal_congr
    filter_upwards [hae] with x hx
    simp only [Dbl, Ev, Od, mem_sdiff, mem_inter_iff, mem_ofPred_eq, free_reach_del_iff hR hZ hx]
  rw [ht, hr, hb]
  exact hmain

/-- **Proposition 8.** A matching measurable for the completion has an augmenting path satisfying (20)
that avoids any given null set `N`. -/
theorem proposition8_completed (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hint : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞)
    {c₀ c : ℝ} (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1) (h2 : StrictTutte μ G c) (hm : IsMatching G m)
    (hmm : NullMeasurable m μ) {J : ℕ} (hJ : (2 ^ J)⁻¹ ≤ μ.real {x | m x = x}) {N : Set X} (hN : μ N = 0) :
    ∃ p a, IsAugmenting G m p a ∧ (a : ℝ) ≤ pathBound μ G c c₀ J ∧ ∀ i ≤ a, p i ∉ N := by
  obtain ⟨Z, hZm, hZ0, hZ, hcut, hu⟩ := exists_borel_cutOff hG hmm
  have hR := hG.isGraph hfin
  obtain ⟨p, a, hp, ha, havoid⟩ := proposition8 (isGivenBy_del hG hZm hZ) (hR.del hZm).finite
    (lintegral_deg_del_ne_top hfin hint) hc₀ (h1.del hR hZ hZ0) hc0 hc1 (h2.del hR hZ hZ0 hZm)
    (hm.cutOff hR hZ) hcut (hJ.trans_eq hu.symm) hN
  refine ⟨p, a, augmenting_of_cutOff hp, ?_, havoid⟩
  simpa only [pathBound, sumP, sumR, avg_congr (cost_del hR hZ hZ0)] using ha

/-- **Bounded degree (Section 7).** If the uncovered mass `u` is positive, a matching measurable for
the completion has an augmenting path of length at most a constant times `log₂² (2 / u)`. -/
theorem short_path_log_completed (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) {d : ℕ} (hd : ∀ x, deg G x ≤ d) {c₀ c : ℝ}
    (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1) (h2 : StrictTutte μ G c) (hm : IsMatching G m) (hmm : NullMeasurable m μ)
    (hu : 0 < μ.real {x | m x = x}) :
    ∃ p a, IsAugmenting G m p a ∧
      (a : ℝ) ≤ constThree c c₀ * (1 + d) ^ 3 * (shift c + 2) ^ 2 * Real.logb 2 (2 / μ.real {x | m x = x}) ^ 2 := by
  obtain ⟨Z, hZm, hZ0, hZ, hcut, hmass⟩ := exists_borel_cutOff hG hmm
  have hR := hG.isGraph hfin
  obtain ⟨p, a, hp, ha⟩ := short_path_log (isGivenBy_del hG hZm hZ) (hR.del hZm).finite
    (fun x => (deg_del_le hfin x).trans (hd x)) hc₀ (h1.del hR hZ hZ0) hc0 hc1 (h2.del hR hZ hZ0 hZm)
    (hm.cutOff hR hZ) hcut (hu.trans_eq hmass.symm)
  rw [hmass] at ha
  exact ⟨p, a, augmenting_of_cutOff hp, ha⟩

end Paper10
