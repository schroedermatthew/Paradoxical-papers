import Paper3.CycleOrientations

/-!
# Paper 3, Appendix A.1: Borel maximal vertex-disjoint family of canonical simple cycles

Packages Steps 1–5 of Lemma A.1: strict Borel ordering of cycle listings by color word and
starting-vertex balls, single-`ℕ` priority recursion selecting a Borel maximal vertex-disjoint
family of canonical simple cycles hitting every nonrigid component (`exists_keptCycleData`),
and the Borel distance function `distToKept`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

section KeptCycles

variable [Fintype spec.E] [DiscreteTopology spec.E]

/-- Key indexing canonical simple cycles by `(color word, separating radius, ball of that radius)`. -/
abbrev CycKey := Σ _cy : List spec.Col, Σ n : ℕ, spec.BallType n

/-- Borel maximal vertex-disjoint family of canonical simple cycles (Steps 1–4 of Appendix A.1). -/
structure KeptCycleData [MeasurableSpace (BareTree spec)] [BorelSpace (BareTree spec)] where
  encKey : Encodable (CycKey spec)
  keptAt : ℕ → BareTree spec → Prop
  kept_simple : ∀ {N t cy n b}, encKey.decode N = some ⟨cy, n, b⟩ → keptAt N t → spec.IsSimpleCycle t cy
  kept_meas : ∀ N, MeasurableSet {t | keptAt N t}
  kept_disj : ∀ {N₁ N₂ t₁ t₂ cy₁ cy₂ n₁ n₂ b₁ b₂},
    encKey.decode N₁ = some ⟨cy₁, n₁, b₁⟩ → encKey.decode N₂ = some ⟨cy₂, n₂, b₂⟩ →
    keptAt N₁ t₁ → keptAt N₂ t₂ →
    ∀ (i : Fin cy₁.length) (j : Fin cy₂.length),
      bareWalkEnd spec (cy₁.take i.1) t₁ = bareWalkEnd spec (cy₂.take j.1) t₂ →
      N₁ = N₂ ∧ t₁ = t₂
  onKept_hit : ∀ x, ¬ spec.IsRigid x → ∃ w : RWord spec.Col, (x.1 w).1 = true ∧
    ∃ N, match encKey.decode N with
      | none => False
      | some ⟨cy, _, _⟩ => ∃ i : Fin cy.length, keptAt N (bareWalkEnd spec (cy.take i.1).reverse (bareWalkEnd spec w.1 x))
  onKept_meas : MeasurableSet {x | ∃ N, match encKey.decode N with
    | none => False
    | some ⟨cy, _, _⟩ => ∃ i : Fin cy.length, keptAt N (bareWalkEnd spec (cy.take i.1).reverse x)}
  dist_meas : ∀ r, MeasurableSet {x |
    (∃ k, ∃ w ∈ RWord.ballFinset (Col := spec.Col) k, (x.1 w).1 = true ∧
      ∃ N, match encKey.decode N with
        | none => False
        | some ⟨cy, _, _⟩ => ∃ i : Fin cy.length, keptAt N (bareWalkEnd spec (cy.take i.1).reverse (bareWalkEnd spec w.1 x))) ∧
    (if h : ∃ k, ∃ w ∈ RWord.ballFinset (Col := spec.Col) k, (x.1 w).1 = true ∧
        ∃ N, match encKey.decode N with
          | none => False
          | some ⟨cy, _, _⟩ => ∃ i : Fin cy.length, keptAt N (bareWalkEnd spec (cy.take i.1).reverse (bareWalkEnd spec w.1 x))
     then Nat.find h else 0) = r}

omit [DiscreteTopology spec.E] in
/-- Construct a `KeptCycleData spec` by Steps 1–5 of Appendix A.1. -/
theorem exists_keptCycleData [MeasurableSpace (BareTree spec)] [BorelSpace (BareTree spec)] :
    Nonempty (KeptCycleData spec) := by
  -- Step 1: Strict Borel linear order on `BareTree spec × List spec.Col`.
  let ballRank (n : ℕ) (t : BareTree spec) : ℕ :=
    (Fintype.equivFin (spec.BallType n) (spec.ballCode n t)).1
  have hballRank_inj : ∀ n t₁ t₂, ballRank n t₁ = ballRank n t₂ ↔ spec.ballCode n t₁ = spec.ballCode n t₂ :=
    fun n t₁ t₂ => by
      constructor
      · intro h; exact (Fintype.equivFin (spec.BallType n)).injective (Fin.ext h)
      · intro h; simp [ballRank, h]
  have hballRank_lc : ∀ n, IsLocallyConstant (ballRank n) := fun n =>
    (spec.isLocallyConstant_ballCode n).comp (fun b => (Fintype.equivFin (spec.BallType n) b).1)
  let treeLt (t₁ t₂ : BareTree spec) : Prop :=
    ∃ n, (∀ m < n, spec.ballCode m t₁ = spec.ballCode m t₂) ∧ ballRank n t₁ < ballRank n t₂
  have htreeLt_trans : ∀ {t₁ t₂ t₃}, treeLt t₁ t₂ → treeLt t₂ t₃ → treeLt t₁ t₃ := by
    rintro t₁ t₂ t₃ ⟨n₁, heq1, hlt1⟩ ⟨n₂, heq2, hlt2⟩
    rcases lt_trichotomy n₁ n₂ with h | rfl | h
    · refine ⟨n₁, fun m hm => (heq1 m hm).trans (heq2 m (lt_trans hm h)), ?_⟩
      rwa [(hballRank_inj n₁ t₂ t₃).mpr (heq2 n₁ h)] at hlt1
    · exact ⟨n₁, fun m hm => (heq1 m hm).trans (heq2 m hm), lt_trans hlt1 hlt2⟩
    · refine ⟨n₂, fun m hm => (heq1 m (lt_trans hm h)).trans (heq2 m hm), ?_⟩
      rwa [← (hballRank_inj n₂ t₁ t₂).mpr (heq1 n₂ h)] at hlt2
  have htreeLt_trich : ∀ t₁ t₂, t₁ ≠ t₂ → treeLt t₁ t₂ ∨ treeLt t₂ t₁ := fun t₁ t₂ hne => by
    have hex := spec.exists_ballCode_ne hne
    let n := Nat.find hex
    have hne_n : spec.ballCode n t₁ ≠ spec.ballCode n t₂ := Nat.find_spec hex
    have heq_lt : ∀ m < n, spec.ballCode m t₁ = spec.ballCode m t₂ := fun m hm => by
      by_contra h; exact Nat.find_min hex hm h
    have hrne : ballRank n t₁ ≠ ballRank n t₂ := fun h => hne_n ((hballRank_inj n t₁ t₂).mp h)
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · exact Or.inl ⟨n, heq_lt, hlt⟩
    · exact Or.inr ⟨n, fun m hm => (heq_lt m hm).symm, hgt⟩
  let : Encodable (List spec.Col) := Encodable.ofCountable _
  let cycleLt (p₁ p₂ : BareTree spec × List spec.Col) : Prop :=
    Encodable.encode p₁.2 < Encodable.encode p₂.2 ∨ (p₁.2 = p₂.2 ∧ treeLt p₁.1 p₂.1)
  have hcycleLt_trans : ∀ {p₁ p₂ p₃}, cycleLt p₁ p₂ → cycleLt p₂ p₃ → cycleLt p₁ p₃ := by
    rintro p₁ p₂ p₃ (h1 | ⟨he1, h1⟩) (h2 | ⟨he2, h2⟩)
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, htreeLt_trans h1 h2⟩
  have hcycleLt_trich : ∀ p₁ p₂, p₁ ≠ p₂ → cycleLt p₁ p₂ ∨ cycleLt p₂ p₁ := fun p₁ p₂ hne => by
    by_cases hc : p₁.2 = p₂.2
    · have ht : p₁.1 ≠ p₂.1 := fun h => hne (Prod.ext h hc)
      rcases htreeLt_trich p₁.1 p₂.1 ht with h | h
      · exact Or.inl (Or.inr ⟨hc, h⟩)
      · exact Or.inr (Or.inr ⟨hc.symm, h⟩)
    · have hene : Encodable.encode p₁.2 ≠ Encodable.encode p₂.2 := fun h => hc (Encodable.encode_injective h)
      rcases lt_or_gt_of_ne hene with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  -- Step 2: Canonical cycles and their Borel measurability.
  let IsCan (t : BareTree spec) (cy : List spec.Col) : Prop :=
    spec.IsSimpleCycle t cy ∧ ∀ p ∈ spec.orientations t cy, p ≠ (t, cy) → cycleLt (t, cy) p
  have hex_can : ∀ t cy, spec.IsSimpleCycle t cy →
      ∃ p ∈ spec.orientations t cy, IsCan p.1 p.2 := by
    intro t cy hcy
    have hmin_fin : ∀ (S : Finset (BareTree spec × List spec.Col)), S.Nonempty →
        ∃ m ∈ S, ∀ p ∈ S, p ≠ m → cycleLt m p := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨m, hmS, hm⟩ := ih hs
          have hne : a ≠ m := fun h => ha (h ▸ hmS)
          rcases hcycleLt_trich a m hne with hlt | hlt
          · refine ⟨a, Finset.mem_insert_self a s, fun p hp hpne => ?_⟩
            rcases Finset.mem_insert.mp hp with rfl | hps
            · exact (hpne rfl).elim
            · by_cases hpm : p = m
              · rwa [hpm]
              · exact hcycleLt_trans hlt (hm p hps hpm)
          · refine ⟨m, Finset.mem_insert_of_mem hmS, fun p hp hpne => ?_⟩
            rcases Finset.mem_insert.mp hp with rfl | hps
            · exact hlt
            · exact hm p hps hpne
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun p hp hpne => (hpne (Finset.mem_singleton.mp hp)).elim⟩
    have hpos_cy : 0 < cy.length := by have := hcy.1; omega
    have hne : (spec.orientations t cy).Nonempty := ⟨(t, cy), spec.self_mem_orientations t hpos_cy⟩
    obtain ⟨p, hp, hmin⟩ := hmin_fin (spec.orientations t cy) hne
    have hp_cyc : spec.IsSimpleCycle p.1 p.2 := by
      simp only [orientations, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact spec.isSimpleCycle_rotCycle hcy k.2
      · exact spec.isSimpleCycle_rotCycle (spec.isSimpleCycle_reverse hcy) (by simp)
    refine ⟨p, hp, hp_cyc, fun q hq hqne => ?_⟩
    rw [spec.orientations_eq_of_mem hcy hp] at hq
    exact hmin q hq hqne
  have hmeas_treeLt : ∀ (f : BareTree spec → BareTree spec), Continuous f →
      MeasurableSet {t | treeLt t (f t)} := fun f hf => by
    have hEq : {t | treeLt t (f t)} =
        ⋃ n : ℕ, ((⋂ m : Fin n, {t | spec.ballCode m.1 t = spec.ballCode m.1 (f t)}) ∩
          {t | ballRank n t < ballRank n (f t)}) := by
      ext t; simp only [Set.mem_ofPred_eq, treeLt, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨n, hm, hlt⟩; exact ⟨n, fun m => hm m.1 m.2, hlt⟩
      · rintro ⟨n, hm, hlt⟩; exact ⟨n, fun m hmn => hm ⟨m, hmn⟩, hlt⟩
    rw [hEq]
    refine MeasurableSet.iUnion fun n => (MeasurableSet.iInter fun m => ?_).inter ?_
    · have hc := (spec.isLocallyConstant_ballCode m.1).continuous.prodMk
        ((spec.isLocallyConstant_ballCode m.1).continuous.comp hf)
      exact ((isClosed_discrete {p : spec.BallType m.1 × spec.BallType m.1 | p.1 = p.2}).preimage hc).measurableSet
    · have hc := (hballRank_lc n).continuous.prodMk ((hballRank_lc n).continuous.comp hf)
      exact ((isClosed_discrete {p : ℕ × ℕ | p.1 < p.2}).preimage hc).measurableSet
  have hmeas_simple : ∀ cy : List spec.Col, MeasurableSet {t | spec.IsSimpleCycle t cy} := fun cy => by
    have hEq : {t | spec.IsSimpleCycle t cy} =
        {t | 2 ≤ cy.length ∧ cy.IsChain (· ≠ ·) ∧ cy.head? ≠ cy.getLast?} ∩
        (⋂ k : Fin cy.length, {t | ((bareWalkEnd spec (cy.take k.1) t).1 (RWord.single cy[k.1])).1 = true}) ∩
        {t | bareWalkEnd spec cy t = t} ∩
        (⋂ i : Fin cy.length, ⋂ j : Fin cy.length, ⋂ _ : i.1 < j.1,
          {t | bareWalkEnd spec (cy.take i.1) t ≠ bareWalkEnd spec (cy.take j.1) t}) := by
      ext t
      simp only [IsSimpleCycle, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨⟨⟨⟨h1, h2, h3⟩, fun k => h4 k.1 k.2⟩, h5⟩, fun i j hij => h6 i.1 j.1 hij j.2⟩
      · rintro ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩
        exact ⟨h1, h2, h3, fun k hk => h4 ⟨k, hk⟩, h5, fun i j hij hj => h6 ⟨i, lt_trans hij hj⟩ ⟨j, hj⟩ hij⟩
    rw [hEq]
    refine (((MeasurableSet.const _).inter (MeasurableSet.iInter fun k => ?_)).inter ?_).inter ?_
    · have hc : Continuous (fun t => ((bareWalkEnd spec (cy.take k.1) t).1 (RWord.single cy[k.1])).1) :=
        continuous_fst.comp ((continuous_apply _).comp (continuous_subtypeVal.comp (spec.continuous_bareWalkEnd _)))
      exact (isClosed_eq hc continuous_const).measurableSet
    · exact (isClosed_eq (spec.continuous_bareWalkEnd cy) continuous_id).measurableSet
    · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
      exact (isOpen_ne_fun (spec.continuous_bareWalkEnd _) (spec.continuous_bareWalkEnd _)).measurableSet
  have hmeas_can : ∀ cy : List spec.Col, MeasurableSet {t | IsCan t cy} := fun cy => by
    let checkPair (f : BareTree spec → BareTree spec) (cy' : List spec.Col) : Set (BareTree spec) :=
      {t | (f t, cy') = (t, cy)} ∪ {t | cycleLt (t, cy) (f t, cy')}
    have hcheck_meas : ∀ f cy', Continuous f → MeasurableSet (checkPair f cy') := fun f cy' hf => by
      have h1 : MeasurableSet {t | (f t, cy') = (t, cy)} := by
        by_cases hc : cy' = cy
        · subst hc; simpa using (isClosed_eq hf continuous_id).measurableSet
        · simp [hc]
      have h2 : MeasurableSet {t | cycleLt (t, cy) (f t, cy')} := by
        by_cases hlt : Encodable.encode cy < Encodable.encode cy'
        · have : {t | cycleLt (t, cy) (f t, cy')} = Set.univ := by ext t; simp [cycleLt, hlt]
          rw [this]; exact MeasurableSet.univ
        · by_cases heq : cy = cy'
          · subst heq
            have : {t | cycleLt (t, cy) (f t, cy)} = {t | treeLt t (f t)} := by
              ext t; simp [cycleLt]
            rw [this]; exact hmeas_treeLt f hf
          · have : {t | cycleLt (t, cy) (f t, cy')} = ∅ := by ext t; simp [cycleLt, hlt, heq]
            rw [this]; exact MeasurableSet.empty
      exact h1.union h2
    have hEq : {t | IsCan t cy} = {t | spec.IsSimpleCycle t cy} ∩
        (⋂ k : Fin cy.length, checkPair (fun t => (spec.rotCycle t cy k.1).1) (cy.drop k.1 ++ cy.take k.1)) ∩
        (⋂ k : Fin cy.length, checkPair (fun t => (spec.rotCycle t cy.reverse k.1).1)
          (cy.reverse.drop k.1 ++ cy.reverse.take k.1)) := by
      ext t
      simp only [IsCan, orientations, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, checkPair, Set.mem_union, rotCycle]
      constructor
      · rintro ⟨hs, hlt⟩
        refine ⟨⟨hs, fun k => ?_⟩, fun k => ?_⟩
        · by_cases he : (bareWalkEnd spec (cy.take k.1) t, cy.drop k.1 ++ cy.take k.1) = (t, cy)
          · exact Or.inl he
          · exact Or.inr (hlt _ (Or.inl ⟨k, rfl⟩) he)
        · by_cases he : (bareWalkEnd spec (cy.reverse.take k.1) t,
              cy.reverse.drop k.1 ++ cy.reverse.take k.1) = (t, cy)
          · exact Or.inl he
          · exact Or.inr (hlt _ (Or.inr ⟨k, rfl⟩) he)
      · rintro ⟨⟨hs, h1⟩, h2⟩
        refine ⟨hs, fun p hp hne => ?_⟩
        rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rcases h1 k with he | hl; exact (hne he).elim; exact hl
        · rcases h2 k with he | hl; exact (hne he).elim; exact hl
    rw [hEq]
    exact ((hmeas_simple cy).inter (MeasurableSet.iInter fun k =>
      hcheck_meas _ _ (spec.continuous_bareWalkEnd _))).inter
      (MeasurableSet.iInter fun k => hcheck_meas _ _ (spec.continuous_bareWalkEnd _))
  -- Step 3: Separating radius for cycles of the same pattern `cy`.
  let sepCyc (cy : List spec.Col) (n : ℕ) (t : BareTree spec) : Prop :=
    ∀ w ∈ (RWord.ballFinset (Col := spec.Col) (2 * cy.length)).erase RWord.nil,
      bareWalkEnd spec w.1 t ≠ t → spec.ballCode n (bareWalkEnd spec w.1 t) ≠ spec.ballCode n t
  have hsepCyc_closed : ∀ cy n, IsClosed {t | sepCyc cy n t} := fun cy n => by
    have hEq : {t | sepCyc cy n t} =
        ⋂ w ∈ (RWord.ballFinset (Col := spec.Col) (2 * cy.length)).erase RWord.nil,
          ({t | bareWalkEnd spec w.1 t = t} ∪
           {t | spec.ballCode n (bareWalkEnd spec w.1 t) ≠ spec.ballCode n t}) := by
      ext t; simp only [Set.mem_ofPred_eq, sepCyc, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h w hw; by_cases he : bareWalkEnd spec w.1 t = t
        · exact Or.inl he
        · exact Or.inr (h w hw he)
      · intro h w hw hne; rcases h w hw with he | hc; exact (hne he).elim; exact hc
    rw [hEq]
    refine isClosed_biInter fun w _ => (isClosed_eq (spec.continuous_bareWalkEnd w.1) continuous_id).union ?_
    have hc := ((spec.isLocallyConstant_ballCode n).continuous.comp (spec.continuous_bareWalkEnd w.1)).prodMk
      (spec.isLocallyConstant_ballCode n).continuous
    exact (isClosed_discrete {p : spec.BallType n × spec.BallType n | p.1 ≠ p.2}).preimage hc
  have hsepCyc_exists : ∀ cy t, ∃ n, sepCyc cy n t := fun cy t => by
    let B := (RWord.ballFinset (Col := spec.Col) (2 * cy.length)).erase RWord.nil
    have h1 : ∀ w ∈ B, ∃ nw, bareWalkEnd spec w.1 t ≠ t →
        spec.ballCode nw (bareWalkEnd spec w.1 t) ≠ spec.ballCode nw t := fun w _ => by
      by_cases hne : bareWalkEnd spec w.1 t ≠ t
      · obtain ⟨nw, hnw⟩ := spec.exists_ballCode_ne hne
        exact ⟨nw, fun _ => hnw⟩
      · exact ⟨0, fun h => (hne h).elim⟩
    choose f hf using h1
    refine ⟨B.attach.sup (fun w => f w.1 w.2), fun w hw hne => ?_⟩
    have hle : f w hw ≤ B.attach.sup (fun u => f u.1 u.2) :=
      Finset.le_sup (f := fun u : {u // u ∈ B} => f u.1 u.2) (Finset.mem_attach B ⟨w, hw⟩)
    exact fun heq => hf w hw hne (spec.ballCode_mono hle heq)
  let cycRad (cy : List spec.Col) (t : BareTree spec) : ℕ := Nat.find (hsepCyc_exists cy t)
  have hcycRad_meas : ∀ cy n, MeasurableSet {t | cycRad cy t = n} := fun cy n => by
    have hEq : {t | cycRad cy t = n} =
        {t | sepCyc cy n t} ∩ (⋂ k : Fin n, {t | sepCyc cy k.1 t}ᶜ) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, cycRad]
      constructor
      · intro h; refine ⟨h ▸ Nat.find_spec (hsepCyc_exists cy t), fun k hsk => ?_⟩
        have := Nat.find_min' (hsepCyc_exists cy t) hsk; omega
      · rintro ⟨hsn, hnot⟩
        have hle := Nat.find_min' (hsepCyc_exists cy t) hsn
        have hge : n ≤ Nat.find (hsepCyc_exists cy t) := by
          by_contra h; exact hnot ⟨_, Nat.lt_of_not_ge h⟩ (Nat.find_spec (hsepCyc_exists cy t))
        omega
    rw [hEq]
    exact (hsepCyc_closed cy n).measurableSet.inter
      (MeasurableSet.iInter fun k => (hsepCyc_closed cy k.1).measurableSet.compl)
  -- Step 4: Single-ℕ priority recursion selecting maximal vertex-disjoint canonical cycles.
  let encKey : Encodable (CycKey spec) := Encodable.ofCountable _
  let cycPriority (t : BareTree spec) (cy : List spec.Col) : ℕ :=
    Encodable.encode (⟨cy, cycRad cy t, spec.ballCode (cycRad cy t) t⟩ : CycKey spec)
  let keptStep (N : ℕ) (prev : ∀ M < N, BareTree spec → Prop) (t : BareTree spec) : Prop :=
    match Encodable.decode (α := CycKey spec) N with
    | none => False
    | some ⟨cy, n, b⟩ =>
      IsCan t cy ∧ cycRad cy t = n ∧ spec.ballCode n t = b ∧
      ∀ M (hM : M < N),
        match Encodable.decode (α := CycKey spec) M with
        | none => True
        | some ⟨cy', _, _⟩ =>
          ∀ (i : Fin cy.length) (j : Fin cy'.length),
            ¬ prev M hM (bareWalkEnd spec (cy.take i.1 ++ (cy'.take j.1).reverse) t)
  let keptAt : ℕ → BareTree spec → Prop := Nat.lt_wfRel.wf.fix keptStep
  have hkept_eq : ∀ N t, keptAt N t ↔ keptStep N (fun M _ => keptAt M) t :=
    fun N t => by rw [show keptAt N = keptStep N (fun M _ => keptAt M) from WellFounded.fix_eq _ _ _]
  have hkept_meas : ∀ N, MeasurableSet {t | keptAt N t} := fun N => by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      have hEq : {t | keptAt N t} = {t | keptStep N (fun M _ => keptAt M) t} := by
        ext t; exact hkept_eq N t
      rw [hEq]
      cases hdec : Encodable.decode (α := CycKey spec) N with
      | none => simp [keptStep, hdec]
      | some p =>
        rcases p with ⟨cy, n, b⟩
        have hEq2 : {t | keptStep N (fun M _ => keptAt M) t} =
            {t | IsCan t cy} ∩ {t | cycRad cy t = n} ∩ {t | spec.ballCode n t = b} ∩
            (⋂ M : Fin N, match Encodable.decode (α := CycKey spec) M.1 with
              | none => Set.univ
              | some ⟨cy', _, _⟩ =>
                ⋂ i : Fin cy.length, ⋂ j : Fin cy'.length,
                  {t | keptAt M.1 (bareWalkEnd spec (cy.take i.1 ++ (cy'.take j.1).reverse) t)}ᶜ) := by
          ext t
          simp only [keptStep, hdec, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨⟨⟨h1, h2⟩, h3⟩, fun M => ?_⟩
            have hM := h4 M.1 M.2
            cases hdecM : Encodable.decode (α := CycKey spec) M.1 with
            | none => trivial
            | some q =>
              rcases q with ⟨cy', _, _⟩
              rw [hdecM] at hM
              simpa using hM
          · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            refine ⟨h1, h2, h3, fun M hM => ?_⟩
            have hM' := h4 ⟨M, hM⟩
            cases hdecM : Encodable.decode (α := CycKey spec) M with
            | none => trivial
            | some q =>
              rcases q with ⟨cy', _, _⟩
              rw [hdecM] at hM'
              simpa using hM'
        rw [hEq2]
        refine (((hmeas_can cy).inter (hcycRad_meas cy n)).inter
          ((spec.isLocallyConstant_ballCode n).isClopen_fiber b).isOpen.measurableSet).inter
          (MeasurableSet.iInter fun M => ?_)
        cases hdecM : Encodable.decode (α := CycKey spec) M.1 with
        | none => exact MeasurableSet.univ
        | some q =>
          rcases q with ⟨cy', _, _⟩
          exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
            ((ih M.1 M.2).preimage (spec.continuous_bareWalkEnd _).measurable).compl
  -- Vertex-disjointness of kept cycles.
  have hkept_disj : ∀ {N₁ N₂ t₁ t₂ cy₁ n₁ b₁ cy₂ n₂ b₂}
      (hdec1 : Encodable.decode (α := CycKey spec) N₁ = some ⟨cy₁, n₁, b₁⟩)
      (hdec2 : Encodable.decode (α := CycKey spec) N₂ = some ⟨cy₂, n₂, b₂⟩),
      keptAt N₁ t₁ → keptAt N₂ t₂ →
      ∀ (i : Fin cy₁.length) (j : Fin cy₂.length),
        bareWalkEnd spec (cy₁.take i.1) t₁ = bareWalkEnd spec (cy₂.take j.1) t₂ →
        N₁ = N₂ ∧ t₁ = t₂ := by
    intro N₁ N₂ t₁ t₂ cy₁ n₁ b₁ cy₂ n₂ b₂ hdec1 hdec2 hk1 hk2 i j hij
    have ht2_eq : t₂ = bareWalkEnd spec (cy₁.take i.1 ++ (cy₂.take j.1).reverse) t₁ := by
      rw [spec.bareWalkEnd_append, hij, spec.bareWalkEnd_reverse_invol]
    have ht1_eq : t₁ = bareWalkEnd spec (cy₂.take j.1 ++ (cy₁.take i.1).reverse) t₂ := by
      rw [spec.bareWalkEnd_append, ← hij, spec.bareWalkEnd_reverse_invol]
    rcases lt_trichotomy N₁ N₂ with hlt | rfl | hgt
    · have hk2' := (hkept_eq N₂ t₂).mp hk2
      simp only [keptStep, hdec2] at hk2'
      have hcontra := hk2'.2.2.2 N₁ hlt
      simp only [hdec1] at hcontra
      exact (hcontra j i (ht1_eq ▸ hk1)).elim
    · rw [hdec1] at hdec2
      have hpair := Option.some.inj hdec2
      have hcy_eq : cy₁ = cy₂ := congrArg Sigma.fst hpair
      subst hcy_eq
      have hn_eq : n₁ = n₂ := by cases hpair; rfl
      subst hn_eq
      have hb_eq : b₁ = b₂ := by cases hpair; rfl
      subst hb_eq
      refine ⟨rfl, ?_⟩
      by_contra htne
      let w := reduceList (cy₁.take i.1 ++ (cy₁.take j.1).reverse)
      have hw_end : bareWalkEnd spec w.1 t₁ = t₂ := by
        rw [spec.bareWalkEnd_reduceList]; exact ht2_eq.symm
      have hw_ne : w ≠ RWord.nil := fun h => htne (by rw [← hw_end, h]; rfl)
      have hw_len : w.1.length ≤ 2 * cy₁.length := by
        calc w.1.length ≤ (cy₁.take i.1 ++ (cy₁.take j.1).reverse).length := reduceList_length_le _
          _ ≤ 2 * cy₁.length := by simp; have := i.2; have := j.2; omega
      have hw_mem : w ∈ (RWord.ballFinset (Col := spec.Col) (2 * cy₁.length)).erase RWord.nil :=
        Finset.mem_erase.mpr ⟨hw_ne, RWord.mem_ballFinset hw_len⟩
      have hk1' := (hkept_eq N₁ t₁).mp hk1
      have hk2' := (hkept_eq N₁ t₂).mp hk2
      simp only [keptStep, hdec1] at hk1' hk2'
      have hsep := Nat.find_spec (hsepCyc_exists cy₁ t₁)
      change sepCyc cy₁ (cycRad cy₁ t₁) t₁ at hsep
      rw [hk1'.2.1] at hsep
      have hneq_b := hsep w hw_mem (by rw [hw_end]; exact Ne.symm htne)
      rw [hw_end, hk1'.2.2.1, hk2'.2.2.1] at hneq_b
      exact hneq_b rfl
    · have hk1' := (hkept_eq N₁ t₁).mp hk1
      simp only [keptStep, hdec1] at hk1'
      have hcontra := hk1'.2.2.2 N₂ hgt
      simp only [hdec2] at hcontra
      exact (hcontra i j (ht2_eq ▸ hk2)).elim
  -- Step 5: `onKept` and distance to `onKept`.
  let onKeptAt (N : ℕ) (x : BareTree spec) : Prop :=
    match Encodable.decode (α := CycKey spec) N with
    | none => False
    | some ⟨cy, _, _⟩ => ∃ i : Fin cy.length, keptAt N (bareWalkEnd spec (cy.take i.1).reverse x)
  let onKept (x : BareTree spec) : Prop := ∃ N, onKeptAt N x
  have honKept_hit : ∀ x, ¬ spec.IsRigid x → ∃ w : RWord spec.Col,
      (x.1 w).1 = true ∧ onKept (bareWalkEnd spec w.1 x) := fun x hnr => by
    obtain ⟨t₀, cy₀, hreach0, hcyc0⟩ := spec.exists_simpleCycle_of_not_isRigid hnr
    obtain ⟨⟨t, cy⟩, hp_mem, hcan⟩ := hex_can t₀ cy₀ hcyc0
    have hreach_t0_t : spec.Reachable t₀ t := by
      simp only [orientations, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp_mem
      rcases hp_mem with ⟨k, hk⟩ | ⟨k, hk⟩
      · have ht_eq : t = bareWalkEnd spec (cy₀.take k.1) t₀ := (congrArg Prod.fst hk).symm
        have hch : (cy₀.take k.1).IsChain (· ≠ ·) := hcyc0.2.1.take k.1
        have hact : ∀ (m : ℕ) (hm : m < (cy₀.take k.1).length),
            ((bareWalkEnd spec ((cy₀.take k.1).take m) t₀).1 (RWord.single (cy₀.take k.1)[m])).1 = true := by
          intro m hm
          have hmk : m < k.1 := by simp at hm; omega
          have ht : (cy₀.take k.1).take m = cy₀.take m := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hmk)]
          simpa [ht, List.getElem_take] using hcyc0.2.2.2.1 m (lt_trans hmk k.2)
        exact ⟨⟨cy₀.take k.1, hch⟩, spec.present_of_active_chain t₀ _ hch hact, ht_eq.symm⟩
      · have ht_eq : t = bareWalkEnd spec (cy₀.reverse.take k.1) t₀ := (congrArg Prod.fst hk).symm
        have hrev0 := spec.isSimpleCycle_reverse hcyc0
        have hch : (cy₀.reverse.take k.1).IsChain (· ≠ ·) := hrev0.2.1.take k.1
        have hact : ∀ (m : ℕ) (hm : m < (cy₀.reverse.take k.1).length),
            ((bareWalkEnd spec ((cy₀.reverse.take k.1).take m) t₀).1
              (RWord.single (cy₀.reverse.take k.1)[m])).1 = true := by
          intro m hm
          have hmk : m < k.1 := by simp at hm; omega
          have ht : (cy₀.reverse.take k.1).take m = cy₀.reverse.take m := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hmk)]
          have hget : (cy₀.reverse.take k.1)[m]'hm = cy₀.reverse[m]'(by rw [List.length_reverse]; exact lt_trans hmk k.2) :=
            List.getElem_take
          rw [ht, hget]
          exact hrev0.2.2.2.1 m (by rw [List.length_reverse]; exact lt_trans hmk k.2)
        exact ⟨⟨cy₀.reverse.take k.1, hch⟩, spec.present_of_active_chain t₀ _ hch hact, ht_eq.symm⟩
    have hreach_x_t : spec.Reachable x t := spec.reachable_trans hreach0 hreach_t0_t
    let N := cycPriority t cy
    have hdecN : Encodable.decode (α := CycKey spec) N =
        some ⟨cy, cycRad cy t, spec.ballCode (cycRad cy t) t⟩ := Encodable.encodek _
    by_cases hkN : keptAt N t
    · obtain ⟨w, hw, hweq⟩ := hreach_x_t
      refine ⟨w, hw, N, ?_⟩
      simp only [onKeptAt, hdecN, hweq]
      have hcy_pos : 0 < cy.length := by have : 2 ≤ cy.length := hcan.1.1; omega
      exact ⟨⟨0, hcy_pos⟩, by simpa [bareWalkEnd] using hkN⟩
    · have hkN' : ¬ keptStep N (fun M _ => keptAt M) t := fun h => hkN ((hkept_eq N t).mpr h)
      simp only [keptStep, hdecN, hcan, true_and, not_forall] at hkN'
      obtain ⟨M, hM, hfail⟩ := hkN'
      cases hdecM : Encodable.decode (α := CycKey spec) M with
      | none => simp [hdecM] at hfail
      | some q =>
        rcases q with ⟨cy', n', b'⟩
        simp only [hdecM, not_forall, Classical.not_not] at hfail
        obtain ⟨i, j, hkM⟩ := hfail
        let z := bareWalkEnd spec (cy.take i.1) t
        have hch : (cy.take i.1).IsChain (· ≠ ·) := hcan.1.2.1.take i.1
        have hact : ∀ (m : ℕ) (hm : m < (cy.take i.1).length),
            ((bareWalkEnd spec ((cy.take i.1).take m) t).1 (RWord.single (cy.take i.1)[m])).1 = true := by
          intro m hm
          have hmi : m < i.1 := by simp at hm; omega
          have ht : (cy.take i.1).take m = cy.take m := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hmi)]
          simpa [ht, List.getElem_take] using hcan.1.2.2.2.1 m (lt_trans hmi i.2)
        have hreach_t_z : spec.Reachable t z :=
          ⟨⟨cy.take i.1, hch⟩, spec.present_of_active_chain t _ hch hact, rfl⟩
        obtain ⟨w, hw, hweq⟩ := spec.reachable_trans hreach_x_t hreach_t_z
        refine ⟨w, hw, M, ?_⟩
        simp only [onKeptAt, hdecM, hweq]
        refine ⟨j, ?_⟩
        simpa [z, spec.bareWalkEnd_append] using hkM
  have honKept_meas : MeasurableSet {x | onKept x} := by
    have hEq : {x | onKept x} = ⋃ N : ℕ, match Encodable.decode (α := CycKey spec) N with
        | none => ∅
        | some ⟨cy, _, _⟩ => ⋃ i : Fin cy.length,
            {x | keptAt N (bareWalkEnd spec (cy.take i.1).reverse x)} := by
      ext x; simp only [onKept, onKeptAt, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨N, hN⟩; refine ⟨N, ?_⟩
        cases hdec : Encodable.decode (α := CycKey spec) N with
        | none => simp [hdec] at hN
        | some q => rcases q with ⟨cy, _, _⟩; rw [hdec] at hN; simpa using hN
      · rintro ⟨N, hN⟩; refine ⟨N, ?_⟩
        cases hdec : Encodable.decode (α := CycKey spec) N with
        | none => simp [hdec] at hN
        | some q => rcases q with ⟨cy, _, _⟩; rw [hdec] at hN; simpa using hN
    rw [hEq]
    refine MeasurableSet.iUnion fun N => ?_
    cases hdec : Encodable.decode (α := CycKey spec) N with
    | none => exact MeasurableSet.empty
    | some q =>
      rcases q with ⟨cy, _, _⟩
      exact MeasurableSet.iUnion fun i => (hkept_meas N).preimage (spec.continuous_bareWalkEnd _).measurable
  -- Distance to `onKept`.
  let within (r : ℕ) (x : BareTree spec) : Prop :=
    ∃ w ∈ RWord.ballFinset (Col := spec.Col) r, (x.1 w).1 = true ∧ onKept (bareWalkEnd spec w.1 x)
  let hasKept (x : BareTree spec) : Prop := ∃ r, within r x
  let distToKept (x : BareTree spec) : ℕ := if h : hasKept x then Nat.find h else 0
  have hwithin_meas : ∀ r, MeasurableSet {x | within r x} := fun r => by
    have hEq : {x | within r x} = ⋃ w ∈ RWord.ballFinset (Col := spec.Col) r,
        ({x | (x.1 w).1 = true} ∩ {x | onKept (bareWalkEnd spec w.1 x)}) := by
      ext x; simp only [Set.mem_ofPred_eq, within, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, h1, h2⟩
      · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, h1, h2⟩
    rw [hEq]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ => ?_
    have hc : Continuous (fun x : BareTree spec => (x.1 w).1) :=
      continuous_fst.comp ((continuous_apply w).comp continuous_subtypeVal)
    exact (isClosed_eq hc continuous_const).measurableSet.inter
      (honKept_meas.preimage (spec.continuous_bareWalkEnd w.1).measurable)
  have hdist_meas : ∀ r, MeasurableSet {x | hasKept x ∧ distToKept x = r} := fun r => by
    have hEq : {x | hasKept x ∧ distToKept x = r} =
        {x | within r x} ∩ (⋂ k : Fin r, {x | within k.1 x}ᶜ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, distToKept]
      constructor
      · rintro ⟨hx, hr⟩
        rw [dite_eq_left hx] at hr
        refine ⟨hr ▸ Nat.find_spec hx, fun k hk => ?_⟩
        have h1 := Nat.find_min' hx hk
        have h2 := k.2
        omega
      · rintro ⟨hwr, hnot⟩
        have hx : hasKept x := ⟨r, hwr⟩
        refine ⟨hx, ?_⟩
        rw [dite_eq_left hx]
        have hle := Nat.find_min' hx hwr
        have hge : r ≤ Nat.find hx := by
          by_contra h; exact hnot ⟨_, Nat.lt_of_not_ge h⟩ (Nat.find_spec hx)
        omega
    rw [hEq]
    exact (hwithin_meas r).inter (MeasurableSet.iInter fun k => (hwithin_meas k.1).compl)
  exact ⟨{
    encKey := encKey
    keptAt := keptAt
    kept_simple := fun hdec hk => by
      have hk' := (hkept_eq _ _).mp hk
      simp only [keptStep, hdec] at hk'
      exact hk'.1.1
    kept_meas := hkept_meas
    kept_disj := hkept_disj
    onKept_hit := honKept_hit
    onKept_meas := honKept_meas
    dist_meas := hdist_meas }⟩

end KeptCycles
end TreeSpec
end Paper3
