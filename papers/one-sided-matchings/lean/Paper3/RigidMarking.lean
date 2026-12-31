import Paper3.RigidColoring

/-!
# Paper 3, Appendix A.2 (Lemma A.2): Borel distance marking on rigid trees

Proves coordinatewise measurability into `FullTree spec` (`measurable_into_fullTree`) and
**Lemma A.2** (`lemmaA2_mark_rigid`): there exists a Borel map `ι : BareTree spec → FullTree spec`
commuting with rerooting on rigid trees, returning `t` on `forget`, and zeroing all extra free bits.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

section FiniteEdge
variable [Fintype spec.E] [DiscreteTopology spec.E]

/-! ### Measurability into `FullTree spec` from coordinate fibers -/

omit [DiscreteTopology spec.E] in
/-- A map `f : α → FullTree spec` is Borel measurable if every finite-coordinate fiber is measurable. -/
theorem measurable_into_fullTree {α : Type*} [MeasurableSpace α]
    [MeasurableSpace (FullTree spec)] [BorelSpace (FullTree spec)]
    (f : α → FullTree spec)
    (h1 : ∀ (w : RWord spec.Col) (v : Bool × spec.VType × spec.E × Bool),
      MeasurableSet {a | (f a).1.1 w = v})
    (h2 : ∀ (w : RWord spec.Col) (n : ℕ) (b : Bool),
      MeasurableSet {a | (f a).1.2.1 w n = b})
    (h3 : ∀ (w : RWord spec.Col) (j : ℕ) (c : Fin (RWord.paletteSize d (j + 1))),
      MeasurableSet {a | (f a).1.2.2 w j = c}) :
    Measurable f := by
  let Box (N : ℕ) :=
    ((w : RWord.ballFinset (Col := spec.Col) N) → Bool × spec.VType × spec.E × Bool) ×
    ((w : RWord.ballFinset (Col := spec.Col) N) → Fin N → Bool) ×
    ((w : RWord.ballFinset (Col := spec.Col) N) → (j : Fin N) → Fin (RWord.paletteSize d (j.1 + 1)))
  let proj (N : ℕ) (x : FullTree spec) : Box N :=
    (fun w => x.1.1 w.1, fun w m => x.1.2.1 w.1 m.1, fun w j => x.1.2.2 w.1 j.1)
  have hproj_meas : ∀ (N : ℕ) (q : Box N), MeasurableSet (f ⁻¹' (proj N ⁻¹' {q})) := fun N q => by
    have hEq : f ⁻¹' (proj N ⁻¹' {q}) =
        (⋂ w : RWord.ballFinset (Col := spec.Col) N, {a | (f a).1.1 w.1 = q.1 w}) ∩
        ((⋂ w : RWord.ballFinset (Col := spec.Col) N, ⋂ m : Fin N, {a | (f a).1.2.1 w.1 m.1 = q.2.1 w m}) ∩
         (⋂ w : RWord.ballFinset (Col := spec.Col) N, ⋂ j : Fin N, {a | (f a).1.2.2 w.1 j.1 = q.2.2 w j})) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, proj]
      constructor
      · intro h
        exact ⟨fun w => congrFun (congrArg Prod.fst h) w,
          ⟨fun w m => congrFun (congrFun (congrArg (fun p : Box N => p.2.1) h) w) m,
           fun w j => congrFun (congrFun (congrArg (fun p : Box N => p.2.2) h) w) j⟩⟩
      · rintro ⟨h1a, h2a, h3a⟩
        exact Prod.ext (funext h1a) (Prod.ext (funext fun w => funext (h2a w))
          (funext fun w => funext (h3a w)))
    rw [hEq]
    exact (MeasurableSet.iInter fun w => h1 w.1 (q.1 w)).inter
      ((MeasurableSet.iInter fun w => MeasurableSet.iInter fun m => h2 w.1 m.1 (q.2.1 w m)).inter
       (MeasurableSet.iInter fun w => MeasurableSet.iInter fun j => h3 w.1 j.1 (q.2.2 w j)))
  apply measurable_of_isOpen
  intro U hU
  have hcov : ∀ x ∈ U, ∃ (N : ℕ), proj N ⁻¹' {proj N x} ⊆ U := fun x hxU => by
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVopen, hVeq⟩ := hU
    have hxV : x.1 ∈ V := by
      have : x ∈ Subtype.val ⁻¹' V := by rwa [hVeq]
      exact this
    have hVnhds : V ∈ nhds x.1 := hVopen.mem_nhds hxV
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hVnhds
    obtain ⟨V₁, hV₁, V₂₃, hV₂₃, hsub1⟩ := hVnhds
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hV₂₃
    obtain ⟨V₂, hV₂, V₃, hV₃, hsub2⟩ := hV₂₃
    rw [nhds_pi, Filter.mem_pi'] at hV₁ hV₂ hV₃
    obtain ⟨I₁, t₁, ht₁, hpi₁⟩ := hV₁
    obtain ⟨I₂, t₂, ht₂, hpi₂⟩ := hV₂
    obtain ⟨I₃, t₃, ht₃, hpi₃⟩ := hV₃
    have hJ₂ : ∀ w ∈ I₂, ∃ J : Finset ℕ, ∀ g : ℕ → Bool,
        (∀ m ∈ J, g m = x.1.2.1 w m) → g ∈ t₂ w := fun w _ => by
      have hm := ht₂ w
      rw [nhds_pi, Filter.mem_pi'] at hm
      obtain ⟨J, s, hs, hpi⟩ := hm
      refine ⟨J, fun g hg => hpi fun m hmJ => ?_⟩
      rw [hg m hmJ]; exact mem_of_mem_nhds (hs m)
    have hJ₃ : ∀ w ∈ I₃, ∃ J : Finset ℕ, ∀ g : (j : ℕ) → Fin (RWord.paletteSize d (j + 1)),
        (∀ j ∈ J, g j = x.1.2.2 w j) → g ∈ t₃ w := fun w _ => by
      have hm := ht₃ w
      rw [nhds_pi, Filter.mem_pi'] at hm
      obtain ⟨J, s, hs, hpi⟩ := hm
      refine ⟨J, fun g hg => hpi fun j hjJ => ?_⟩
      rw [hg j hjJ]; exact mem_of_mem_nhds (hs j)
    choose J₂ hJ₂_spec using hJ₂
    choose J₃ hJ₃_spec using hJ₃
    let N₁ := I₁.sup fun w => w.1.length
    let N₂ := I₂.sup fun w => w.1.length
    let N₃ := I₃.sup fun w => w.1.length
    let M₂ := I₂.attach.sup fun w => (J₂ w.1 w.2).sup id + 1
    let M₃ := I₃.attach.sup fun w => (J₃ w.1 w.2).sup id + 1
    let N := max (max N₁ (max N₂ N₃)) (max M₂ M₃)
    refine ⟨N, fun y hy => ?_⟩
    have hy_eq : proj N y = proj N x := hy
    have h1y : y.1.1 ∈ V₁ := hpi₁ fun w hw => by
      have hlen : w.1.length ≤ N := le_trans (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length) hw)
        (le_trans (le_max_left _ _) (le_max_left _ _))
      have heq := congrFun (congrArg Prod.fst hy_eq) ⟨w, RWord.mem_ballFinset hlen⟩
      change y.1.1 w = x.1.1 w at heq
      rw [heq]; exact mem_of_mem_nhds (ht₁ w)
    have h2y : y.1.2.1 ∈ V₂ := hpi₂ fun w hw => hJ₂_spec w hw (y.1.2.1 w) fun m hm => by
      have hlen : w.1.length ≤ N := le_trans (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length) hw)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      have hm_lt : m < N := by
        have h1 : m ≤ (J₂ w hw).sup id := Finset.le_sup (f := id) hm
        have h2 : (J₂ w hw).sup id + 1 ≤ M₂ :=
          Finset.le_sup (f := fun u : {u // u ∈ I₂} => (J₂ u.1 u.2).sup id + 1) (Finset.mem_attach I₂ ⟨w, hw⟩)
        have h3 : M₂ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      have heq := congrFun (congrFun (congrArg (fun p : Box N => p.2.1) hy_eq)
        ⟨w, RWord.mem_ballFinset hlen⟩) ⟨m, hm_lt⟩
      exact heq
    have h3y : y.1.2.2 ∈ V₃ := hpi₃ fun w hw => hJ₃_spec w hw (y.1.2.2 w) fun j hj => by
      have hlen : w.1.length ≤ N := le_trans (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length) hw)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      have hj_lt : j < N := by
        have h1 : j ≤ (J₃ w hw).sup id := Finset.le_sup (f := id) hj
        have h2 : (J₃ w hw).sup id + 1 ≤ M₃ :=
          Finset.le_sup (f := fun u : {u // u ∈ I₃} => (J₃ u.1 u.2).sup id + 1) (Finset.mem_attach I₃ ⟨w, hw⟩)
        have h3 : M₃ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      have heq := congrFun (congrFun (congrArg (fun p : Box N => p.2.2) hy_eq)
        ⟨w, RWord.mem_ballFinset hlen⟩) ⟨j, hj_lt⟩
      exact heq
    have hyV : y.1 ∈ V := hsub1 ⟨h1y, hsub2 ⟨h2y, h3y⟩⟩
    change y ∈ Subtype.val ⁻¹' V at hyV
    rwa [hVeq] at hyV
  have hEq : U = ⋃ (N : ℕ) (q : Box N) (_ : proj N ⁻¹' {q} ⊆ U), proj N ⁻¹' {q} := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := hcov x hx
      exact ⟨N, proj N x, hN, rfl⟩
    · rintro ⟨N, q, hsub, hx⟩
      exact hsub hx
  rw [hEq, Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun N => ?_
  rw [Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun q => ?_
  rw [Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun _ => hproj_meas N q


/-- **Lemma A.2 (marking the rigid trees, Appendix A.2)**: There is a Borel map
`ι : BareTree spec → FullTree spec` commuting with rerooting on rigid trees such that
forgetting the extra bits and distance marks of `ι t` returns `t` (and all extra free bits
`n ≥ 1` vanish). -/
theorem lemmaA2_mark_rigid
    [MeasurableSpace (BareTree spec)] [BorelSpace (BareTree spec)]
    [MeasurableSpace (FullTree spec)] [BorelSpace (FullTree spec)] :
    ∃ ι : BareTree spec → FullTree spec,
      Measurable ι ∧
      (∀ t, spec.IsRigid t → spec.forget (ι t) = t) ∧
      (∀ t, spec.IsRigid t → ∀ w n, 0 < n → (ι t).1.2.1 w n = false) ∧
      (∀ t c, spec.IsRigid t → (t.1 (RWord.single c)).1 = true →
        ι (spec.bareTurn c t) = spec.fullTurn c (ι t)) := by
  choose col hcol_borel hcol_prop using fun j => spec.exists_borel_distMark_root j
  obtain ⟨s₀, hs₀⟩ := spec.nonempty_allowedStar
  obtain ⟨x₀, _⟩ := spec.exists_fullTree_with_rootStar s₀ hs₀
  let rawOf (t : BareTree spec) : FullRaw spec :=
    (t.1,
     fun w n => if n = 0 then (t.1 w).2.2.2 else false,
     fun w j => if (t.1 w).1 = true then col j (bareWalkEnd spec w.1 t)
       else ⟨0, RWord.paletteSize_pos d (j + 1)⟩)
  have hvalid : ∀ t, spec.IsRigid t → spec.IsFullValid (rawOf t) := fun t hrig => by
    refine ⟨t.2, fun w => rfl, fun w hf => ⟨fun n => by
      dsimp only [rawOf]; split_ifs with h0
      · exact (t.2.2.2.2.1 w hf).2.2
      · rfl, fun j => by
        have hf' : (t.1 w).1 = false := hf
        change (if (t.1 w).1 = true then col j (bareWalkEnd spec w.1 t) else _) = _
        simp [hf']⟩, fun u v j hu hv hpos hle => ?_⟩
    have hu' : (t.1 u).1 = true := hu
    have hv' : (t.1 v).1 = true := hv
    change (if (t.1 u).1 = true then col j (bareWalkEnd spec u.1 t) else _) ≠
      (if (t.1 v).1 = true then col j (bareWalkEnd spec v.1 t) else _)
    simp only [hu', hv', ↓reduceIte]
    let tu := bareWalkEnd spec u.1 t
    let w := wordBetween u v
    have hrig_u : spec.IsRigid tu := (spec.isRigid_bareWalkEnd_present hu).mpr hrig
    have htu_w : (tu.1 w).1 = true := by
      have hc := (spec.bareWalkEnd_present_coords t u hu).2 w
      rw [hc.1]; dsimp only [w, wordBetween]; rw [foldr_step_reverse_cancel]; exact hv
    have hwlen : w.1.length = RWord.dist u v := wordBetween_length u v
    have hwne : w ≠ RWord.nil := fun h => by rw [h] at hwlen; simp [RWord.nil] at hwlen; omega
    have hne := hcol_prop j tu w hrig_u htu_w hwne (hwlen.le.trans hle)
    dsimp only [tu, w] at hne
    rw [spec.bareWalkEnd_wordBetween u v t] at hne
    exact Ne.symm hne
  let ι (t : BareTree spec) : FullTree spec :=
    if h : spec.IsRigid t then ⟨rawOf t, hvalid t h⟩ else x₀
  have hmeas_rig : MeasurableSet {t : BareTree spec | spec.IsRigid t} := spec.measurableSet_isRigid
  have hι_meas : Measurable ι := by
    apply spec.measurable_into_fullTree ι
    · intro w v
      have h1 : MeasurableSet ({t | spec.IsRigid t} ∩ {t | (t.1 w) = v}) :=
        hmeas_rig.inter (isClosed_eq ((continuous_apply w).comp continuous_subtypeVal) continuous_const).measurableSet
      have h2 : MeasurableSet ({t | spec.IsRigid t}ᶜ ∩ {t | x₀.1.1 w = v}) :=
        hmeas_rig.compl.inter (MeasurableSet.const _)
      have hEq : {t | (ι t).1.1 w = v} =
          ({t | spec.IsRigid t} ∩ {t | t.1 w = v}) ∪ ({t | spec.IsRigid t}ᶜ ∩ {t | x₀.1.1 w = v}) := by
        ext t; by_cases h : spec.IsRigid t <;> simp [ι, rawOf, h]
      rw [hEq]; exact h1.union h2
    · intro w n b
      have h1 : MeasurableSet ({t | spec.IsRigid t} ∩ {t | (if n = 0 then (t.1 w).2.2.2 else false) = b}) := by
        refine hmeas_rig.inter ?_
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]
          have hc : Continuous (fun t : BareTree spec => (t.1 w).2.2.2) :=
            (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp
              ((continuous_apply w).comp continuous_subtypeVal)
          exact (isClosed_eq hc continuous_const).measurableSet
        · simp only [hn, ↓reduceIte]; exact MeasurableSet.const _
      have h2 : MeasurableSet ({t | spec.IsRigid t}ᶜ ∩ {t | x₀.1.2.1 w n = b}) :=
        hmeas_rig.compl.inter (MeasurableSet.const _)
      have hEq : {t | (ι t).1.2.1 w n = b} =
          ({t | spec.IsRigid t} ∩ {t | (if n = 0 then (t.1 w).2.2.2 else false) = b}) ∪
          ({t | spec.IsRigid t}ᶜ ∩ {t | x₀.1.2.1 w n = b}) := by
        ext t; by_cases h : spec.IsRigid t <;> simp [ι, rawOf, h]
      rw [hEq]; exact h1.union h2
    · intro w j c
      have hc_pres : MeasurableSet {t : BareTree spec | (t.1 w).1 = true} :=
        (isClosed_eq (continuous_fst.comp ((continuous_apply w).comp continuous_subtypeVal))
          continuous_const).measurableSet
      have hcol_w : MeasurableSet {t : BareTree spec | col j (bareWalkEnd spec w.1 t) = c} :=
        (hcol_borel j c).preimage (spec.continuous_bareWalkEnd w.1).measurable
      have hrig_part : MeasurableSet ({t | spec.IsRigid t} ∩
          {t | (if (t.1 w).1 = true then col j (bareWalkEnd spec w.1 t)
                else ⟨0, RWord.paletteSize_pos d (j + 1)⟩) = c}) := by
        refine hmeas_rig.inter ?_
        have hsplit : {t : BareTree spec | (if (t.1 w).1 = true then col j (bareWalkEnd spec w.1 t)
            else ⟨0, RWord.paletteSize_pos d (j + 1)⟩) = c} =
            ({t | (t.1 w).1 = true} ∩ {t | col j (bareWalkEnd spec w.1 t) = c}) ∪
            ({t | (t.1 w).1 = true}ᶜ ∩ {t | (⟨0, RWord.paletteSize_pos d (j + 1)⟩ : Fin _) = c}) := by
          ext t; by_cases hp : (t.1 w).1 = true <;> simp [hp]
        rw [hsplit]
        exact (hc_pres.inter hcol_w).union (hc_pres.compl.inter (MeasurableSet.const _))
      have hnonrig_part : MeasurableSet ({t | spec.IsRigid t}ᶜ ∩ {t | x₀.1.2.2 w j = c}) :=
        hmeas_rig.compl.inter (MeasurableSet.const _)
      have hEq : {t | (ι t).1.2.2 w j = c} =
          ({t | spec.IsRigid t} ∩ {t | (if (t.1 w).1 = true then col j (bareWalkEnd spec w.1 t)
            else ⟨0, RWord.paletteSize_pos d (j + 1)⟩) = c}) ∪
          ({t | spec.IsRigid t}ᶜ ∩ {t | x₀.1.2.2 w j = c}) := by
        ext t; by_cases h : spec.IsRigid t <;> simp [ι, rawOf, h]
      rw [hEq]; exact hrig_part.union hnonrig_part
  refine ⟨ι, hι_meas, fun t hrig => ?_, fun t hrig w n hn => ?_, fun t c hrig hc => ?_⟩
  · apply Subtype.ext; simp [ι, rawOf, hrig, forget]
  · simp [ι, rawOf, hrig, Nat.ne_of_gt hn]
  · have hrig' : spec.IsRigid (spec.bareTurn c t) := (spec.isRigid_bareTurn c hc).mpr hrig
    have hc_full : ((ι t).1.1 (RWord.single c)).1 = true := by simpa [ι, rawOf, hrig] using hc
    apply Subtype.ext
    rw [spec.fullTurn_val_of_active c hc_full]
    simp only [ι, dite_eq_left hrig', dite_eq_left hrig, fullRerootRaw, rawOf]
    refine Prod.ext (spec.bareTurn_val_of_active c hc) (Prod.ext ?_ ?_)
    · funext w n
      rw [spec.bareTurn_val_of_active c hc]
      simp [bareRerootRaw]
    · funext w j
      rw [spec.bareTurn_val_of_active c hc]
      by_cases hw : (t.1 (w.step c)).1 = true <;>
        simp [bareRerootRaw, hw, spec.bareWalkEnd_step]

end FiniteEdge


end TreeSpec
end Paper3
