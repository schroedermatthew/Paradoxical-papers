import Paper3.RigidMarking
import Paper3.KeptCycles

/-!
# Paper 3, Appendix A.1 (Lemma A.1): Borel non-backtracking choice on nonrigid trees

Completes **Lemma A.1** (`lemmaA1_nonrigid_choice`) using `KeptCycleData` (Steps 6–10:
forward cycle choice on kept cycles, least distance-decreasing color off kept cycles, Borel
measurability, non-backtracking, and eventual periodicity) and proves the non-backtracking
eventually periodic ray corollary (`nonrigid_ray_eventually_periodic`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

section FiniteEdgeChoice

variable [Fintype spec.E] [DiscreteTopology spec.E]

omit [DiscreteTopology spec.E] in
/-- **Lemma A.1 (a choice on nonrigid trees, Appendix A.1)**: There is a Borel map
`a : BareTree spec → spec.Col` assigning to every nonrigid `t` an active color at its root
such that never `a t = γ` and `a (bareTurn γ t) = γ` together, and the forward orbit
`t, a t · t, ...` is eventually periodic. -/
theorem lemmaA1_nonrigid_choice [Nonempty spec.Col]
    [MeasurableSpace (BareTree spec)] [BorelSpace (BareTree spec)] :
    ∃ a : BareTree spec → spec.Col,
      IsBorelMap a ∧
      (∀ t, ¬ spec.IsRigid t → (t.1 (RWord.single (a t))).1 = true) ∧
      (∀ t, ¬ spec.IsRigid t → a (spec.bareTurn (a t) t) ≠ a t) ∧
      (∀ t, ¬ spec.IsRigid t → ∃ N p, 0 < p ∧
        ∀ n ≥ N, (fun x => spec.bareTurn (a x) x)^[n + p] t =
          (fun x => spec.bareTurn (a x) x)^[n] t) := by
  obtain ⟨kd⟩ := spec.exists_keptCycleData
  let _ : Encodable (CycKey spec) := kd.encKey
  let keptAt := kd.keptAt
  have hkept_meas := kd.kept_meas
  let onKeptAt (N : ℕ) (x : BareTree spec) : Prop :=
    match Encodable.decode (α := CycKey spec) N with
    | none => False
    | some ⟨cy, _, _⟩ => ∃ i : Fin cy.length, keptAt N (bareWalkEnd spec (cy.take i.1).reverse x)
  let onKept (x : BareTree spec) : Prop := ∃ N, onKeptAt N x
  have honKept_hit : ∀ x, ¬ spec.IsRigid x → ∃ w : RWord spec.Col,
      (x.1 w).1 = true ∧ onKept (bareWalkEnd spec w.1 x) := kd.onKept_hit
  have honKept_meas : MeasurableSet {x | onKept x} := kd.onKept_meas
  let within (r : ℕ) (x : BareTree spec) : Prop :=
    ∃ w ∈ RWord.ballFinset (Col := spec.Col) r, (x.1 w).1 = true ∧ onKept (bareWalkEnd spec w.1 x)
  let hasKept (x : BareTree spec) : Prop := ∃ r, within r x
  let distToKept (x : BareTree spec) : ℕ := if h : hasKept x then Nat.find h else 0
  have hdist_meas : ∀ r, MeasurableSet {x | hasKept x ∧ distToKept x = r} := kd.dist_meas
  -- Step 6: Define `a : BareTree spec → spec.Col`.
  let cDef : spec.Col := Classical.arbitrary spec.Col
  let colOrd (c : spec.Col) : ℕ := (Fintype.equivFin spec.Col c).1
  let onKeptChoice (x : BareTree spec) : spec.Col :=
    if h : onKept x then
      match hdec : Encodable.decode (α := CycKey spec) (Classical.choose h) with
      | none => cDef
      | some ⟨cy, _, _⟩ =>
        have hN : ∃ i : Fin cy.length,
            keptAt (Classical.choose h) (bareWalkEnd spec (cy.take i.1).reverse x) := by
          have h1 : onKeptAt (Classical.choose h) x := Classical.choose_spec h
          dsimp only [onKeptAt] at h1
          rw [hdec] at h1
          exact h1
        cy[(Classical.choose hN).1]
    else cDef
  -- Unique characterization of `onKeptChoice`.
  have honKeptChoice_eq : ∀ {N x cy n b}
      (hdec : Encodable.decode (α := CycKey spec) N = some ⟨cy, n, b⟩)
      (i : Fin cy.length), keptAt N (bareWalkEnd spec (cy.take i.1).reverse x) →
      onKeptChoice x = cy[i.1] := by
    intro N x cy n b hdec i hk
    have hx : onKept x := ⟨N, by simp [onKeptAt, hdec]; exact ⟨i, hk⟩⟩
    simp only [onKeptChoice, dite_eq_left hx]
    set N' := Classical.choose hx
    have hN' : onKeptAt N' x := Classical.choose_spec hx
    split
    · rename_i hnone
      dsimp only [onKeptAt] at hN'; rw [hnone] at hN'; exact hN'.elim
    · rename_i cy' n' b' hdec'
      have hN'ex : ∃ j : Fin cy'.length, keptAt N' (bareWalkEnd spec (cy'.take j.1).reverse x) := by
        dsimp only [onKeptAt] at hN'; rw [hdec'] at hN'; exact hN'
      set j := Classical.choose hN'ex
      have hj : keptAt N' (bareWalkEnd spec (cy'.take j.1).reverse x) := Classical.choose_spec hN'ex
      have hEqX : bareWalkEnd spec (cy.take i.1) (bareWalkEnd spec (cy.take i.1).reverse x) =
          bareWalkEnd spec (cy'.take j.1) (bareWalkEnd spec (cy'.take j.1).reverse x) := by
        have h1 : bareWalkEnd spec (cy.take i.1) (bareWalkEnd spec (cy.take i.1).reverse x) = x := by
          simpa using spec.bareWalkEnd_reverse_invol (cy.take i.1).reverse x
        have h2 : bareWalkEnd spec (cy'.take j.1) (bareWalkEnd spec (cy'.take j.1).reverse x) = x := by
          simpa using spec.bareWalkEnd_reverse_invol (cy'.take j.1).reverse x
        rw [h1, h2]
      obtain ⟨hNN', htt'⟩ := kd.kept_disj hdec hdec' hk hj i j hEqX
      rw [hNN'] at hdec hk
      rw [hdec] at hdec'
      have hp := Option.some.inj hdec'
      have hcy_eq : cy = cy' := congrArg Sigma.fst hp
      subst hcy_eq
      have hsimple := kd.kept_simple hdec hk
      set t0 := bareWalkEnd spec (cy.take i.1).reverse x
      have hx1 : bareWalkEnd spec (cy.take i.1) t0 = bareWalkEnd spec (cy.take j.1) t0 := by
        have h1 : bareWalkEnd spec (cy.take i.1) t0 = x := by
          simpa [t0] using spec.bareWalkEnd_reverse_invol (cy.take i.1).reverse x
        have h2 : bareWalkEnd spec (cy.take j.1) t0 = x := by
          rw [htt']; simpa using spec.bareWalkEnd_reverse_invol (cy.take j.1).reverse x
        rw [h1, h2]
      have hij : i.1 = j.1 := by
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact (hsimple.2.2.2.2.2 i.1 j.1 hlt j.2 hx1).elim
        · exact heq
        · exact (hsimple.2.2.2.2.2 j.1 i.1 hgt i.2 hx1.symm).elim
      show cy[j.1] = cy[i.1]
      simp [hij]
  let decStep (x : BareTree spec) (c : spec.Col) : Prop :=
    (x.1 (RWord.single c)).1 = true ∧ hasKept (spec.bareTurn c x) ∧
    distToKept (spec.bareTurn c x) < distToKept x
  let offKeptChoice (x : BareTree spec) : spec.Col :=
    if h : ∃ c : spec.Col, decStep x c then
      let S := Finset.univ.filter fun c => decStep x c
      have hS : S.Nonempty := by obtain ⟨c, hc⟩ := h; exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      let m := (S.image colOrd).min' (hS.image colOrd)
      (Fintype.equivFin spec.Col).symm ⟨m, by
        have hm : m ∈ S.image colOrd := Finset.min'_mem _ _
        obtain ⟨c, _, hcm⟩ := Finset.mem_image.mp hm
        rw [← hcm]; exact (Fintype.equivFin spec.Col c).2⟩
    else cDef
  let a (x : BareTree spec) : spec.Col :=
    if onKept x then onKeptChoice x else offKeptChoice x
  -- Step 7: Properties of `offKeptChoice` when `hasKept x ∧ ¬ onKept x`.
  have hdecStep_exists : ∀ x, hasKept x → ¬ onKept x → ∃ c, decStep x c := fun x hx hnot => by
    have hwr : within (distToKept x) x := by
      simp only [distToKept, dite_eq_left hx]; exact Nat.find_spec hx
    obtain ⟨w, hwball, hwpres, hwon⟩ := hwr
    have hwlen : w.1.length ≤ distToKept x := spec.length_le_of_mem_ballFinset hwball
    have hwne : w ≠ RWord.nil := fun h => hnot (by
      have h1 : bareWalkEnd spec RWord.nil.1 x = x := rfl
      rw [h, h1] at hwon; exact hwon)
    rcases w with ⟨wl, hwch⟩
    cases wl with
    | nil => exact (hwne rfl).elim
    | cons c rest =>
      have hc_act : (x.1 (RWord.single c)).1 = true :=
        spec.bare_present_of_prefix x (w₂ := ⟨c :: rest, hwch⟩) ⟨rest, by simp [RWord.single]⟩ hwpres
      let w' : RWord spec.Col := ⟨rest, hwch.tail⟩
      have hw'_step : w'.step c = ⟨c :: rest, hwch⟩ := by
        apply Subtype.ext
        cases rest with
        | nil => simp [RWord.step, RWord.stepList, w']
        | cons b bs =>
          have hne : c ≠ b := (List.isChain_cons_cons.mp hwch).1
          simp [RWord.step, RWord.stepList, w', hne]
      have hw'_pres : ((spec.bareTurn c x).1 w').1 = true := by
        rw [spec.bareTurn_val_of_active c hc_act]
        simpa [bareRerootRaw, hw'_step] using hwpres
      have hw'_on : onKept (bareWalkEnd spec w'.1 (spec.bareTurn c x)) := hwon
      have hlen' : w'.1.length < distToKept x := by
        have : (⟨c :: rest, hwch⟩ : RWord spec.Col).1.length = w'.1.length + 1 := by simp [w']
        omega
      have hwithin' : within w'.1.length (spec.bareTurn c x) :=
        ⟨w', RWord.mem_ballFinset le_rfl, hw'_pres, hw'_on⟩
      have hhas' : hasKept (spec.bareTurn c x) := ⟨w'.1.length, hwithin'⟩
      have hdist' : distToKept (spec.bareTurn c x) ≤ w'.1.length := by
        simp only [distToKept, dite_eq_left hhas']; exact Nat.find_min' hhas' hwithin'
      exact ⟨c, hc_act, hhas', lt_of_le_of_lt hdist' hlen'⟩
  have hoffKept_spec : ∀ x, hasKept x → ¬ onKept x →
      decStep x (offKeptChoice x) ∧ ∀ c', decStep x c' → colOrd (offKeptChoice x) ≤ colOrd c' := by
    intro x hx hnot
    have hex := hdecStep_exists x hx hnot
    simp only [offKeptChoice, dite_eq_left hex]
    set S := Finset.univ.filter fun c => decStep x c
    have hS : S.Nonempty := by obtain ⟨c, hc⟩ := hex; exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    set m := (S.image colOrd).min' (hS.image colOrd)
    have hm_mem : m ∈ S.image colOrd := Finset.min'_mem _ _
    obtain ⟨c, hcS, hcm⟩ := Finset.mem_image.mp hm_mem
    have hceq : (Fintype.equivFin spec.Col).symm ⟨m, by rw [← hcm]; exact (Fintype.equivFin spec.Col c).2⟩ = c := by
      apply (Fintype.equivFin spec.Col).injective
      simp [colOrd, ← hcm]
    rw [hceq]
    refine ⟨(Finset.mem_filter.mp hcS).2, fun c' hc' => ?_⟩
    rw [hcm]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, rfl⟩)
  -- Step 8: `a` is Borel measurable.
  have ha_borel : IsBorelMap a := by
    intro c
    have hon_c : MeasurableSet ({x | onKept x} ∩ a ⁻¹' {c}) := by
      have hEq : {x | onKept x} ∩ a ⁻¹' {c} =
          ⋃ N : ℕ, match Encodable.decode (α := CycKey spec) N with
            | none => ∅
            | some ⟨cy, _, _⟩ => ⋃ i : Fin cy.length, ⋃ _ : cy[i.1] = c,
                {x | keptAt N (bareWalkEnd spec (cy.take i.1).reverse x)} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_iUnion]
        constructor
        · rintro ⟨hx, hac⟩
          simp only [a, hx, ↓reduceIte] at hac
          obtain ⟨N, hN⟩ := hx
          refine ⟨N, ?_⟩
          cases hdec : Encodable.decode (α := CycKey spec) N with
          | none => simp [onKeptAt, hdec] at hN
          | some q =>
            rcases q with ⟨cy, n, b⟩
            simp only [onKeptAt, hdec] at hN
            obtain ⟨i, hi⟩ := hN
            have heq := honKeptChoice_eq hdec i hi
            rw [hac] at heq
            exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨heq.symm, hi⟩⟩
        · rintro ⟨N, hN⟩
          cases hdec : Encodable.decode (α := CycKey spec) N with
          | none => simp [hdec] at hN
          | some q =>
            rcases q with ⟨cy, n, b⟩
            rw [hdec] at hN
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hN
            obtain ⟨i, hci, hi⟩ := hN
            have hx : onKept x := ⟨N, by simp [onKeptAt, hdec]; exact ⟨i, hi⟩⟩
            refine ⟨hx, ?_⟩
            simp only [a, hx, ↓reduceIte, honKeptChoice_eq hdec i hi, hci]
      rw [hEq]
      refine MeasurableSet.iUnion fun N => ?_
      cases hdec : Encodable.decode (α := CycKey spec) N with
      | none => exact MeasurableSet.empty
      | some q =>
        rcases q with ⟨cy, _, _⟩
        exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
          (hkept_meas N).preimage (spec.continuous_bareWalkEnd _).measurable
    have hdec_meas : ∀ c', MeasurableSet {x | decStep x c'} := fun c' => by
      have hEq : {x | decStep x c'} =
          {x | (x.1 (RWord.single c')).1 = true} ∩
          (⋃ r : ℕ, ⋃ k : Fin r,
            {x | hasKept x ∧ distToKept x = r} ∩
            {x | hasKept (spec.bareTurn c' x) ∧ distToKept (spec.bareTurn c' x) = k.1}) := by
        ext x; simp only [decStep, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hx : hasKept x := by
            by_contra h; simp [distToKept, h] at h3
          exact ⟨h1, distToKept x, ⟨distToKept (spec.bareTurn c' x), h3⟩, ⟨hx, rfl⟩, ⟨h2, rfl⟩⟩
        · rintro ⟨h1, r, k, ⟨_, hr⟩, ⟨h2, hk⟩⟩
          exact ⟨h1, h2, by rw [hr, hk]; exact k.2⟩
      rw [hEq]
      have hc : Continuous (fun x : BareTree spec => (x.1 (RWord.single c')).1) :=
        continuous_fst.comp ((continuous_apply (RWord.single c')).comp continuous_subtypeVal)
      exact (isClosed_eq hc continuous_const).measurableSet.inter
        (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun k =>
          (hdist_meas r).inter ((hdist_meas k.1).preimage (spec.bareTurn c').continuous.measurable))
    have hoff_meas : MeasurableSet ({x | onKept x}ᶜ ∩ a ⁻¹' {c}) := by
      have hEx_meas : MeasurableSet {x | ∃ c', decStep x c'} := by
        have hEq : {x | ∃ c', decStep x c'} = ⋃ c' : spec.Col, {x | decStep x c'} := by ext x; simp
        rw [hEq]; exact MeasurableSet.iUnion hdec_meas
      have h1 : MeasurableSet ({x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'} ∩ a ⁻¹' {c}) := by
        have hEq : {x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'} ∩ a ⁻¹' {c} =
            {x | onKept x}ᶜ ∩ {x | decStep x c} ∩
            (⋂ c' : spec.Col, ⋂ _ : colOrd c' < colOrd c, {x | decStep x c'}ᶜ) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_iInter]
          constructor
          · rintro ⟨⟨hnot, hex⟩, hac⟩
            simp only [a, hnot, ↓reduceIte, offKeptChoice, dite_eq_left hex] at hac
            set S := Finset.univ.filter fun c' => decStep x c'
            have hS : S.Nonempty := by obtain ⟨c0, hc0⟩ := hex; exact ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
            set m := (S.image colOrd).min' (hS.image colOrd)
            have hm_eq : m = colOrd c := by
              have := congrArg (fun z => (Fintype.equivFin spec.Col z).1) hac
              simpa [colOrd] using this
            have hm_mem : m ∈ S.image colOrd := Finset.min'_mem _ _
            obtain ⟨c0, hc0S, hc0m⟩ := Finset.mem_image.mp hm_mem
            have hc0_eq : c0 = c := (Fintype.equivFin spec.Col).injective (Fin.ext (hc0m.trans hm_eq))
            refine ⟨⟨hnot, hc0_eq ▸ (Finset.mem_filter.mp hc0S).2⟩, fun c' hlt hc' => ?_⟩
            have hle := Finset.min'_le (S.image colOrd) (colOrd c')
              (Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, rfl⟩)
            omega
          · rintro ⟨⟨hnot, hc⟩, hmin⟩
            have hex : ∃ c', decStep x c' := ⟨c, hc⟩
            refine ⟨⟨hnot, hex⟩, ?_⟩
            simp only [a, hnot, ↓reduceIte, offKeptChoice, dite_eq_left hex]
            set S := Finset.univ.filter fun c' => decStep x c'
            have hS : S.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
            have hm_eq : (S.image colOrd).min' (hS.image colOrd) = colOrd c := by
              apply le_antisymm
              · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)
              · apply Finset.le_min'
                intro y hy
                obtain ⟨c', hc'S, rfl⟩ := Finset.mem_image.mp hy
                by_contra hlt
                exact hmin c' (Nat.lt_of_not_ge hlt) (Finset.mem_filter.mp hc'S).2
            apply (Fintype.equivFin spec.Col).injective
            apply Fin.ext
            simpa [colOrd] using hm_eq
        rw [hEq]
        exact (honKept_meas.compl.inter (hdec_meas c)).inter
          (MeasurableSet.iInter fun c' => MeasurableSet.iInter fun _ => (hdec_meas c').compl)
      have h2 : MeasurableSet ({x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'}ᶜ ∩ a ⁻¹' {c}) := by
        by_cases hcd : cDef = c
        · have hEq : {x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'}ᶜ ∩ a ⁻¹' {c} =
              {x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'}ᶜ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; refine ⟨⟨h1, h2⟩, ?_⟩; simp [a, h1, offKeptChoice, h2, hcd]
          rw [hEq]; exact honKept_meas.compl.inter hEx_meas.compl
        · have hEq : {x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'}ᶜ ∩ a ⁻¹' {c} = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨h1, h2⟩, hac⟩
            simp [a, h1, offKeptChoice, h2] at hac
            exact hcd hac
          rw [hEq]; exact MeasurableSet.empty
      have hsplit : {x | onKept x}ᶜ ∩ a ⁻¹' {c} =
          ({x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'} ∩ a ⁻¹' {c}) ∪
          ({x | onKept x}ᶜ ∩ {x | ∃ c', decStep x c'}ᶜ ∩ a ⁻¹' {c}) := by
        ext x; by_cases h : ∃ c', decStep x c' <;> simp [h]
      rw [hsplit]; exact h1.union h2
    have hsplit : a ⁻¹' {c} = ({x | onKept x} ∩ a ⁻¹' {c}) ∪ ({x | onKept x}ᶜ ∩ a ⁻¹' {c}) := by
      ext x; by_cases h : onKept x <;> simp [h]
    rw [hsplit]; exact hon_c.union hoff_meas
  -- Step 9: Forward-step behavior on kept cycles.
  have honKept_step : ∀ {N x cy n b}
      (hdec : Encodable.decode (α := CycKey spec) N = some ⟨cy, n, b⟩)
      (i : Fin cy.length), keptAt N (bareWalkEnd spec (cy.take i.1).reverse x) →
      (x.1 (RWord.single (a x))).1 = true ∧
      a x = cy[i.1] ∧
      keptAt N (bareWalkEnd spec (cy.take ((i.1 + 1) % cy.length)).reverse (spec.bareTurn (a x) x)) := by
    intro N x cy n b hdec i hk
    have hx : onKept x := ⟨N, by simp [onKeptAt, hdec]; exact ⟨i, hk⟩⟩
    have hax : a x = cy[i.1] := by simp only [a, hx, ↓reduceIte]; exact honKeptChoice_eq hdec i hk
    have hsimple := kd.kept_simple hdec hk
    set t0 := bareWalkEnd spec (cy.take i.1).reverse x
    have hx_eq : bareWalkEnd spec (cy.take i.1) t0 = x := by
      simpa [t0] using spec.bareWalkEnd_reverse_invol (cy.take i.1).reverse x
    have hact : (x.1 (RWord.single (a x))).1 = true := by
      rw [hax, ← hx_eq]; exact hsimple.2.2.2.1 i.1 i.2
    have hnext : bareWalkEnd spec (cy.take ((i.1 + 1) % cy.length)) t0 = spec.bareTurn (a x) x := by
      rw [hax, ← hx_eq]
      by_cases hlt : i.1 + 1 < cy.length
      · rw [Nat.mod_eq_of_lt hlt, List.take_succ_eq_append_getElem i.2, spec.bareWalkEnd_append]
        rfl
      · have heq : i.1 + 1 = cy.length := by omega
        rw [heq, Nat.mod_self, List.take_zero, bareWalkEnd]
        have hsplit : cy = cy.take i.1 ++ [cy[i.1]] := by
          have hne : cy ≠ [] := fun h => Nat.not_lt_zero i.1 (h ▸ i.2)
          have h1 := List.dropLast_append_getLast hne
          rw [List.dropLast_eq_take, List.getLast_eq_getElem] at h1
          have hi_last : cy.length - 1 = i.1 := by omega
          simpa [hi_last] using h1.symm
        conv_lhs => rw [← hsimple.2.2.2.2.1, hsplit]
        rw [spec.bareWalkEnd_append]; rfl
    refine ⟨hact, hax, ?_⟩
    rw [← hnext, spec.bareWalkEnd_reverse_invol]
    exact hk
  -- Step 10: Prove the three properties on nonrigid trees.
  have hhasKept_of_nr : ∀ t, ¬ spec.IsRigid t → hasKept t := fun t hnr => by
    obtain ⟨w, hw, hon⟩ := honKept_hit t hnr
    exact ⟨w.1.length, w, RWord.mem_ballFinset le_rfl, hw, hon⟩
  refine ⟨a, ha_borel, ?_, ?_, ?_⟩
  · intro t hnr
    by_cases hon : onKept t
    · obtain ⟨N, hN⟩ := hon
      cases hdec : Encodable.decode (α := CycKey spec) N with
      | none => simp [onKeptAt, hdec] at hN
      | some q =>
        rcases q with ⟨cy, n, b⟩
        simp only [onKeptAt, hdec] at hN
        obtain ⟨i, hi⟩ := hN
        exact (honKept_step hdec i hi).1
    · simp only [a, hon, ↓reduceIte]
      exact (hoffKept_spec t (hhasKept_of_nr t hnr) hon).1.1
  · intro t hnr
    by_cases hon : onKept t
    · obtain ⟨N, hN⟩ := hon
      cases hdec : Encodable.decode (α := CycKey spec) N with
      | none => simp [onKeptAt, hdec] at hN
      | some q =>
        rcases q with ⟨cy, n, b⟩
        simp only [onKeptAt, hdec] at hN
        obtain ⟨i, hi⟩ := hN
        have hpos_cy : 0 < cy.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
        obtain ⟨_, hax, hk_next⟩ := honKept_step hdec i hi
        have hstep2 := honKept_step hdec ⟨(i.1 + 1) % cy.length, Nat.mod_lt _ hpos_cy⟩ hk_next
        rw [hstep2.2.1, hax]
        exact (spec.isSimpleCycle_adj_ne (kd.kept_simple hdec hi) i.1 i.2).symm
    · have hds := (hoffKept_spec t (hhasKept_of_nr t hnr) hon).1
      have hax : a t = offKeptChoice t := by simp [a, hon]
      rw [hax]
      let y := spec.bareTurn (offKeptChoice t) t
      by_cases hony : onKept y
      · obtain ⟨N, hN⟩ := hony
        cases hdec : Encodable.decode (α := CycKey spec) N with
        | none => simp [onKeptAt, hdec] at hN
        | some q =>
          rcases q with ⟨cy, n, b⟩
          simp only [onKeptAt, hdec] at hN
          obtain ⟨i, hi⟩ := hN
          have hpos_cy : 0 < cy.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
          have hk_next := (honKept_step hdec i hi).2.2
          have hon_next : onKept (spec.bareTurn (a y) y) :=
            ⟨N, by simp [onKeptAt, hdec]; exact ⟨⟨(i.1 + 1) % cy.length, Nat.mod_lt _ hpos_cy⟩, hk_next⟩⟩
          intro heq
          rw [heq] at hon_next
          change onKept (spec.bareTurn (offKeptChoice t) (spec.bareTurn (offKeptChoice t) t)) at hon_next
          rw [spec.bareTurn_invol] at hon_next
          exact hon hon_next
      · have hdsy := (hoffKept_spec y hds.2.1 hony).1
        have hay : a y = offKeptChoice y := by simp [a, hony]
        intro heq
        rw [hay] at heq
        have hlt := lt_trans hdsy.2.2 hds.2.2
        rw [heq] at hlt
        change distToKept (spec.bareTurn (offKeptChoice t) (spec.bareTurn (offKeptChoice t) t)) <
          distToKept t at hlt
        rw [spec.bareTurn_invol] at hlt
        exact lt_irrefl _ hlt
  · intro t hnr
    let F (x : BareTree spec) : BareTree spec := spec.bareTurn (a x) x
    have hreach_kept : ∀ d x, hasKept x → distToKept x = d → ∃ N, onKept (F^[N] x) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro x hx hd
        by_cases hon : onKept x
        · exact ⟨0, hon⟩
        · have hds := (hoffKept_spec x hx hon).1
          have hax : a x = offKeptChoice x := by simp [a, hon]
          have hFx : F x = spec.bareTurn (offKeptChoice x) x := by simp [F, hax]
          have hlt : distToKept (F x) < d := by rw [← hd, hFx]; exact hds.2.2
          obtain ⟨M, hM⟩ := ih (distToKept (F x)) hlt (F x) (hFx ▸ hds.2.1) rfl
          refine ⟨M + 1, ?_⟩
          rwa [Function.iterate_succ_apply]
    obtain ⟨N, hN_on⟩ := hreach_kept (distToKept t) t (hhasKept_of_nr t hnr) rfl
    obtain ⟨K, hK⟩ := hN_on
    cases hdec : Encodable.decode (α := CycKey spec) K with
    | none => simp [onKeptAt, hdec] at hK
    | some q =>
      rcases q with ⟨cy, n0, b0⟩
      simp only [onKeptAt, hdec] at hK
      obtain ⟨i0, hi0⟩ := hK
      have hpos : 0 < cy.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i0.2
      have hcycle : ∀ m, keptAt K (bareWalkEnd spec (cy.take ((i0.1 + m) % cy.length)).reverse (F^[m] (F^[N] t))) := by
        intro m
        induction m with
        | zero => simpa [Nat.mod_eq_of_lt i0.2] using hi0
        | succ m ih =>
          have hstep := honKept_step hdec ⟨(i0.1 + m) % cy.length, Nat.mod_lt _ hpos⟩ ih
          have hmod : ((i0.1 + m) % cy.length + 1) % cy.length = (i0.1 + (m + 1)) % cy.length := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [Function.iterate_succ_apply', ← hmod]
          exact hstep.2.2
      set t0 := bareWalkEnd spec (cy.take i0.1).reverse (F^[N] t)
      have hpos_eq : ∀ m, F^[m] (F^[N] t) = bareWalkEnd spec (cy.take ((i0.1 + m) % cy.length)) t0 := by
        intro m
        induction m with
        | zero =>
          simp only [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt i0.2, t0]
          have hrev := spec.bareWalkEnd_reverse_invol (cy.take i0.1).reverse (F^[N] t)
          rw [List.reverse_reverse] at hrev
          exact hrev.symm
        | succ m ih =>
          have hk_m := hcycle m
          have hstep := honKept_step hdec ⟨(i0.1 + m) % cy.length, Nat.mod_lt _ hpos⟩ hk_m
          have hax_m : a (F^[m] (F^[N] t)) = cy[(i0.1 + m) % cy.length]'(Nat.mod_lt _ hpos) := hstep.2.1
          have hsimple := kd.kept_simple hdec hi0
          rw [Function.iterate_succ_apply']
          change spec.bareTurn (a (F^[m] (F^[N] t))) (F^[m] (F^[N] t)) = _
          rw [hax_m, ih]
          set j := (i0.1 + m) % cy.length
          have hj : j < cy.length := Nat.mod_lt _ hpos
          have hmod : (i0.1 + (m + 1)) % cy.length = (j + 1) % cy.length := by
            simp only [j]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [hmod]
          by_cases hlt : j + 1 < cy.length
          · rw [Nat.mod_eq_of_lt hlt, List.take_succ_eq_append_getElem hj, spec.bareWalkEnd_append]
            rfl
          · have heq : j + 1 = cy.length := by omega
            rw [heq, Nat.mod_self, List.take_zero, bareWalkEnd]
            have hsplit : cy = cy.take j ++ [cy[j]] := by
              have hne : cy ≠ [] := fun h => by rw [h] at heq; simp at heq
              have h1 := List.dropLast_append_getLast hne
              rw [List.dropLast_eq_take, List.getLast_eq_getElem] at h1
              have hj_last : cy.length - 1 = j := by omega
              simpa [hj_last] using h1.symm
            conv_rhs => rw [← hsimple.2.2.2.2.1, hsplit]
            rw [spec.bareWalkEnd_append]; rfl
      refine ⟨N, cy.length, hpos, fun n hn => ?_⟩
      have h1 : n + cy.length = (n - N + cy.length) + N := by omega
      have h2 : n = (n - N) + N := by omega
      have hL : (fun x => spec.bareTurn (a x) x)^[n + cy.length] t = F^[n - N + cy.length] (F^[N] t) := by
        change F^[n + cy.length] t = _
        conv_lhs => rw [h1]
        rw [Function.iterate_add_apply]
      have hR : (fun x => spec.bareTurn (a x) x)^[n] t = F^[n - N] (F^[N] t) := by
        change F^[n] t = _
        conv_lhs => rw [h2]
        rw [Function.iterate_add_apply]
      rw [hL, hR, hpos_eq, hpos_eq]
      have hmod : (i0.1 + (n - N + cy.length)) % cy.length = (i0.1 + (n - N)) % cy.length := by
        rw [← Nat.add_assoc, Nat.add_mod_right]
      rw [hmod]

end FiniteEdgeChoice

/-- **Consequence of Lemma A.1**: Following a non-backtracking choice map `a` from a nonrigid `t`
produces a present non-backtracking ray `w_n` of length `n` (`w_{n+1}` extends `w_n` by the edge
`a` chosen at the rerooted vertex `w_n · t`, starting with `a t`) whose free bits
`(t.1 w_n).2.2.2` are eventually periodic. -/
theorem nonrigid_ray_eventually_periodic
    (a : BareTree spec → spec.Col)
    (hact : ∀ x, ¬ spec.IsRigid x → (x.1 (RWord.single (a x))).1 = true)
    (hnb : ∀ x, ¬ spec.IsRigid x → a (spec.bareTurn (a x) x) ≠ a x)
    (hper : ∀ x, ¬ spec.IsRigid x → ∃ N p, 0 < p ∧
      ∀ n ≥ N, (fun z => spec.bareTurn (a z) z)^[n + p] x =
        (fun z => spec.bareTurn (a z) z)^[n] x)
    {t : BareTree spec} (hnr : ¬ spec.IsRigid t) :
    ∃ (w : ℕ → RWord spec.Col) (N p : ℕ), 0 < p ∧
      (∀ n, (w n).1.length = n) ∧
      (∀ n, (t.1 (w n)).1 = true) ∧
      (∀ n, (w (n + 1)).1 = (w n).1 ++ [a (bareWalkEnd spec (w n).1 t)]) ∧
      (∀ n, (w (n + 1)).1.head? = some (a t)) ∧
      (∀ n ≥ N, (t.1 (w (n + p))).2.2.2 = (t.1 (w n)).2.2.2) := by
  let F (x : BareTree spec) : BareTree spec := spec.bareTurn (a x) x
  have hnr_iter : ∀ n, ¬ spec.IsRigid (F^[n] t) := fun n => by
    induction n with
    | zero => exact hnr
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ¬ spec.IsRigid (spec.bareTurn (a (F^[k] t)) (F^[k] t))
      rwa [spec.isRigid_bareTurn (a (F^[k] t)) (hact _ ih)]
  let lst (n : ℕ) : List spec.Col := List.ofFn fun i : Fin n => a (F^[i.1] t)
  have hlst_chain : ∀ n, (lst n).IsChain (· ≠ ·) := fun n => by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [lst, List.length_ofFn] at hi
    simp only [lst, List.getElem_ofFn]
    have := hnb (F^[i] t) (hnr_iter i)
    rw [Function.iterate_succ_apply']
    exact Ne.symm this
  let w (n : ℕ) : RWord spec.Col := ⟨lst n, hlst_chain n⟩
  have hlst_succ : ∀ k, lst (k + 1) = lst k ++ [a (F^[k] t)] := fun k => by
    apply List.ext_getElem
    · simp [lst]
    · intro i h1 h2
      have hi_lt : i < k + 1 := by simpa [lst] using h1
      have hL : (lst (k + 1))[i]'h1 = a (F^[i] t) := List.getElem_ofFn h1
      rw [hL]
      by_cases hi : i < k
      · rw [List.getElem_append_left (by simpa [lst] using hi)]
        exact (List.getElem_ofFn (f := fun j : Fin k => a (F^[j.1] t)) _).symm
      · have hik : i = k := by omega
        rw [List.getElem_append_right (by simp [lst]; omega)]
        simp [lst, hik]
  have hwalk : ∀ n, bareWalkEnd spec (lst n) t = F^[n] t := fun n => by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [hlst_succ k, spec.bareWalkEnd_append, ih, Function.iterate_succ_apply']
      rfl
  have hw_pres : ∀ n, (t.1 (w n)).1 = true := fun n => by
    refine spec.present_of_active_chain t (lst n) (hlst_chain n) fun k hk => ?_
    have hk' : k < n := by simpa [lst] using hk
    have htake : (lst n).take k = lst k := by
      apply List.ext_getElem
      · simp [lst]; omega
      · intro i h1 h2
        rw [List.getElem_take]
        have hL : (lst n)[i]'(by simp [lst] at h1; simp [lst]; omega) = a (F^[i] t) := List.getElem_ofFn _
        have hR : (lst k)[i]'h2 = a (F^[i] t) := List.getElem_ofFn h2
        rw [hL, hR]
    have hget : (lst n)[k]'hk = a (F^[k] t) := List.getElem_ofFn hk
    rw [htake, hwalk k, hget]
    exact hact (F^[k] t) (hnr_iter k)
  have hw_bit : ∀ n, (t.1 (w n)).2.2.2 = ((F^[n] t).1 RWord.nil).2.2.2 := fun n => by
    have hc := (spec.bareWalkEnd_present_coords t (w n) (hw_pres n)).2 RWord.nil
    have h1 := hc.2.2
    rw [hwalk n, spec.foldr_step_nil (w n).1 (w n).2] at h1
    exact h1.symm
  obtain ⟨N, p, hpos, hper_t⟩ := hper t hnr
  refine ⟨w, N, p, hpos, fun n => by simp [w, lst], hw_pres,
    fun n => by change lst (n + 1) = lst n ++ [a (bareWalkEnd spec (lst n) t)]; rw [hwalk n, hlst_succ n],
    fun n => ?_, fun n hn => ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp only [w, lst, List.length_ofFn]; omega)]
    congr 1
    exact List.getElem_ofFn (f := fun i : Fin (n + 1) => a (F^[i.1] t)) (by simp only [List.length_ofFn]; omega)
  · rw [hw_bit (n + p), hw_bit n, hper_t n hn]

end TreeSpec
end Paper3
