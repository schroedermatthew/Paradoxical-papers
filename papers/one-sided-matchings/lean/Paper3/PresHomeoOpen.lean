import Paper3.PresentedForest

/-!
# Paper 3, Appendix B.1: Complete space of charge-preserving homeomorphisms and open cycle tests

Defines the complete metric space `PresHomeo μA μB` (`completeSpace_presHomeo`), proves joint
clopen continuity of `wordMap` (`wordMap_joint_clopen_cont`), defines `NoCyclesUpTo`, proves
`isOpen_noCyclesUpTo`, and establishes the length-1 base case `noCyclesUpTo_one`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-! ### 4. Complete metric space of charge-preserving homeomorphisms -/

/-- The space of charge-preserving homeomorphisms `A ≃ₜ B` embedded as a closed subspace of
`C(A, B) × C(B, A)` (Appendix B.1). -/
abbrev PresHomeo {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B] [AddCommGroup Γ]
    (μ : ClopenCharge A Γ) (ν : ClopenCharge B Γ) :=
  {p : C(A, B) × C(B, A) //
    (∀ x : A, p.2 (p.1 x) = x) ∧
    (∀ y : B, p.1 (p.2 y) = y) ∧
    (∀ U : {S : Set A // IsClopen S},
      ν.val ⟨p.2 ⁻¹' U.1, U.2.preimage p.2.continuous⟩ = μ.val U)}

/-- Convert an element of `PresHomeo μ ν` to a `Homeomorph A B`. -/
def PresHomeo.toHomeo {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B] [AddCommGroup Γ]
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ} (p : PresHomeo μ ν) : A ≃ₜ B where
  toFun := p.1.1
  invFun := p.1.2
  left_inv := p.2.1
  right_inv := p.2.2.1
  continuous_toFun := p.1.1.continuous
  continuous_invFun := p.1.2.continuous

theorem PresHomeo.preserves {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [AddCommGroup Γ] {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ} (p : PresHomeo μ ν) :
    μ.Preserves ν p.toHomeo := fun U => by
  have himg : p.toHomeo '' U.1 = p.1.2 ⁻¹' U.1 := by
    ext y
    constructor
    · rintro ⟨x, hxU, rfl⟩; simpa [toHomeo, p.2.1 x] using hxU
    · intro hy; exact ⟨p.1.2 y, hy, p.2.2.1 y⟩
  exact (ν.val_eq_of_eq _ (U.2.preimage p.1.2.continuous) himg).trans (p.2.2.2 U)

/-- Convert a charge-preserving `Homeomorph A B` into `PresHomeo μ ν`. -/
def PresHomeo.ofHomeo {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B] [AddCommGroup Γ]
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ} (f : A ≃ₜ B) (hf : μ.Preserves ν f) :
    PresHomeo μ ν :=
  ⟨(⟨f, f.continuous⟩, ⟨f.symm, f.symm.continuous⟩), f.left_inv, f.right_inv, fun U => by
    have himg : f.symm ⁻¹' U.1 = f '' U.1 := by
      ext y; exact ⟨fun hy => ⟨f.symm y, hy, f.apply_symm_apply y⟩,
        fun ⟨x, hx, h⟩ => by change f.symm y ∈ U.1; rw [← h, f.symm_apply_apply]; exact hx⟩
    exact (ν.val_eq_of_eq _ ⟨f.isClosedMap _ U.2.isClosed, f.isOpenMap _ U.2.isOpen⟩ himg).trans (hf U)⟩

/-- Helper: joint evaluation `(f, x) ↦ f x` is continuous on `C(A, B) × A` for compact metric `A`. -/
theorem continuous_eval_compact_metric {A B : Type*} [MetricSpace A] [CompactSpace A] [MetricSpace B] :
    Continuous (fun q : C(A, B) × A => q.1 q.2) := by
  rw [Metric.continuous_iff]
  intro ⟨f, x⟩ ε hε
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun ⟨g, y⟩ hdist => ?_⟩
  have hfg : dist g f < ε / 2 := (le_max_left (dist g f) (dist y x)).trans_lt (hdist.trans_le (min_le_right _ _))
  have hxy : dist y x < δ₁ := (le_max_right (dist g f) (dist y x)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hpt : dist (g y) (f y) ≤ dist g f := ContinuousMap.dist_apply_le_dist y
  have hucy : dist (f y) (f x) < ε / 2 := huc hxy
  linarith [dist_triangle (g y) (f y) (f x)]

/-- `PresHomeo μ ν` is closed in `C(A, B) × C(B, A)`, hence a `CompleteSpace` when `A, B` are
compact metric spaces. -/
theorem isClosed_presHomeo {A B Γ : Type*} [MetricSpace A] [CompactSpace A]
    [MetricSpace B] [CompactSpace B] [AddCommGroup Γ]
    (μ : ClopenCharge A Γ) (ν : ClopenCharge B Γ) :
    IsClosed {p : C(A, B) × C(B, A) |
      (∀ x : A, p.2 (p.1 x) = x) ∧
      (∀ y : B, p.1 (p.2 y) = y) ∧
      (∀ U : {S : Set A // IsClopen S},
        ν.val ⟨p.2 ⁻¹' U.1, U.2.preimage p.2.continuous⟩ = μ.val U)} := by
  have h1 : IsClosed {p : C(A, B) × C(B, A) | ∀ x : A, p.2 (p.1 x) = x} := by
    have hEq : {p : C(A, B) × C(B, A) | ∀ x : A, p.2 (p.1 x) = x} =
        ⋂ x : A, {p : C(A, B) × C(B, A) | p.2 (p.1 x) = x} := by ext p; simp
    rw [hEq]
    refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    have hfst : Continuous (fun p : C(A, B) × C(B, A) => p.1 x) :=
      continuous_eval_compact_metric.comp (continuous_fst.prodMk continuous_const)
    exact continuous_eval_compact_metric.comp (continuous_snd.prodMk hfst)
  have h2 : IsClosed {p : C(A, B) × C(B, A) | ∀ y : B, p.1 (p.2 y) = y} := by
    have hEq : {p : C(A, B) × C(B, A) | ∀ y : B, p.1 (p.2 y) = y} =
        ⋂ y : B, {p : C(A, B) × C(B, A) | p.1 (p.2 y) = y} := by ext p; simp
    rw [hEq]
    refine isClosed_iInter fun y => isClosed_eq ?_ continuous_const
    have hsnd : Continuous (fun p : C(A, B) × C(B, A) => p.2 y) :=
      continuous_eval_compact_metric.comp (continuous_snd.prodMk continuous_const)
    exact continuous_eval_compact_metric.comp (continuous_fst.prodMk hsnd)
  have h3 : IsClosed {p : C(A, B) × C(B, A) | ∀ U : {S : Set A // IsClopen S},
      ν.val ⟨p.2 ⁻¹' U.1, U.2.preimage p.2.continuous⟩ = μ.val U} := by
    have hEq : {p : C(A, B) × C(B, A) | ∀ U : {S : Set A // IsClopen S},
        ν.val ⟨p.2 ⁻¹' U.1, U.2.preimage p.2.continuous⟩ = μ.val U} =
        ⋂ U : {S : Set A // IsClopen S},
          {p : C(A, B) × C(B, A) | ν.val ⟨p.2 ⁻¹' U.1, U.2.preimage p.2.continuous⟩ = μ.val U} := by
      ext p; simp
    rw [hEq]
    refine isClosed_iInter fun U => ?_
    -- Each such set is clopen (hence closed): `p.2 ⁻¹' U` is locally constant in `p.2`!
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro p hp
    obtain ⟨δ, hδ, hpre⟩ := preimage_eq_of_dist_lt_clopen (B := B) U.2
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have hdist2 : dist q.2 p.2 < δ := (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq
    have hEqU : q.2 ⁻¹' U.1 = p.2 ⁻¹' U.1 := hpre q.2 p.2 hdist2
    intro hqmem
    exact hp ((ν.val_eq_of_eq _ _ hEqU).symm.trans hqmem)
  have hEq : {p : C(A, B) × C(B, A) |
      (∀ x : A, p.2 (p.1 x) = x) ∧ (∀ y : B, p.1 (p.2 y) = y) ∧
      (∀ U : {S : Set A // IsClopen S}, ν.val ⟨p.2 ⁻¹' U.1, U.2.preimage p.2.continuous⟩ = μ.val U)} =
      ({p | ∀ x : A, p.2 (p.1 x) = x} ∩ {p | ∀ y : B, p.1 (p.2 y) = y}) ∩
      {p | ∀ U : {S : Set A // IsClopen S}, ν.val ⟨p.2 ⁻¹' U.1, U.2.preimage p.2.continuous⟩ = μ.val U} := by
    ext p; simp [and_assoc]
  rw [hEq]
  exact (h1.inter h2).inter h3

theorem completeSpace_presHomeo {A B Γ : Type*} [MetricSpace A] [CompactSpace A]
    [MetricSpace B] [CompactSpace B] [AddCommGroup Γ]
    (μ : ClopenCharge A Γ) (ν : ClopenCharge B Γ) : CompleteSpace (PresHomeo μ ν) :=
  (isClosed_presHomeo μ ν).completeSpace_coe


theorem wordMap_joint_clopen_cont {X ι Γ : Type*} [MetricSpace X] [CompactSpace X] [AddCommGroup Γ]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ)
    (w : List (Option ι × Bool)) :
    let Dom : Set (PresHomeo μA μB × X) :=
      {q | q.2 ∈ (wordMap (extendM M A B hAB q.1.toHomeo) w).dom.1}
    IsClopen Dom ∧
    Continuous (fun q : Dom =>
      ((wordMap (extendM M A B hAB q.1.1.toHomeo) w).equiv ⟨q.1.2, q.2⟩).1) := by
  have : CompactSpace A.1 := isCompact_iff_compactSpace.mp A.2.isClosed.isCompact
  have : CompactSpace B.1 := isCompact_iff_compactSpace.mp B.2.isClosed.isCompact
  induction w with
  | nil =>
    refine ⟨isClopen_univ, continuous_snd.comp continuous_subtypeVal⟩
  | cons ℓ rest ih =>
    rcases ih with ⟨hDom_r, hCont_r⟩
    let stepDom (p : PresHomeo μA μB) : Set X := (stepMap (extendM M A B hAB p.toHomeo) ℓ).dom.1
    -- Note `stepDom p` is actually INDEPENDENT of `p`!
    let S0 : Set X := match ℓ with
      | (none, false) => A.1
      | (none, true) => B.1
      | (some i, false) => (M i).dom.1
      | (some i, true) => (M i).rng.1
    have hS0_clop : IsClopen S0 := by
      rcases ℓ with ⟨_ | i, _ | _⟩
      · exact A.2
      · exact B.2
      · exact (M i).dom.2
      · exact (M i).rng.2
    have hstepDom_eq : ∀ p : PresHomeo μA μB, stepDom p = S0 := fun p => by
      rcases ℓ with ⟨_ | i, _ | _⟩ <;> rfl
    -- Step evaluation `stepEval : (PresHomeo μA μB × S0) → X` is continuous!
    let stepEval : (PresHomeo μA μB × S0) → X := fun q =>
      match hℓ : ℓ with
      | (none, false) => (q.1.1.1 ⟨q.2.1, by simpa [S0, hℓ] using q.2.2⟩).1
      | (none, true) => (q.1.1.2 ⟨q.2.1, by simpa [S0, hℓ] using q.2.2⟩).1
      | (some i, false) => ((M i).equiv ⟨q.2.1, by simpa [S0, hℓ] using q.2.2⟩).1
      | (some i, true) => ((M i).equiv.symm ⟨q.2.1, by simpa [S0, hℓ] using q.2.2⟩).1
    have hstepEval_eq : ∀ (p : PresHomeo μA μB) (x : X) (hx : x ∈ (stepMap (extendM M A B hAB p.toHomeo) ℓ).dom.1),
        stepEval (p, ⟨x, hstepDom_eq p ▸ hx⟩) = ((stepMap (extendM M A B hAB p.toHomeo) ℓ).equiv ⟨x, hx⟩).1 := by
      intro p x hx
      rcases ℓ with ⟨_ | i, _ | _⟩ <;> rfl
    have hstepCont : Continuous stepEval := by
      rcases ℓ with ⟨_ | i, _ | _⟩
      · have h1 : Continuous (fun q : PresHomeo μA μB × S0 => (q.1.1.1, (⟨q.2.1, q.2.2⟩ : A.1))) :=
          (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _)
        exact continuous_subtypeVal.comp (continuous_eval_compact_metric.comp h1)
      · have h1 : Continuous (fun q : PresHomeo μA μB × S0 => (q.1.1.2, (⟨q.2.1, q.2.2⟩ : B.1))) :=
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _)
        exact continuous_subtypeVal.comp (continuous_eval_compact_metric.comp h1)
      · have h1 : Continuous (fun q : PresHomeo μA μB × S0 => (⟨q.2.1, q.2.2⟩ : (M i).dom.1)) :=
          Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _
        exact continuous_subtypeVal.comp ((M i).equiv.continuous.comp h1)
      · have h1 : Continuous (fun q : PresHomeo μA μB × S0 => (⟨q.2.1, q.2.2⟩ : (M i).rng.1)) :=
          Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _
        exact continuous_subtypeVal.comp ((M i).equiv.symm.continuous.comp h1)
    let Dom_c : Set (PresHomeo μA μB × X) :=
      {q | q.2 ∈ (wordMap (extendM M A B hAB q.1.toHomeo) (ℓ :: rest)).dom.1}
    let Dom_r : Set (PresHomeo μA μB × X) :=
      {q | q.2 ∈ (wordMap (extendM M A B hAB q.1.toHomeo) rest).dom.1}
    have hU0 : IsClopen (Set.univ ×ˢ S0 : Set (PresHomeo μA μB × X)) :=
      isClopen_univ.prod hS0_clop
    let liftStep : (Set.univ ×ˢ S0 : Set (PresHomeo μA μB × X)) → PresHomeo μA μB × X :=
      fun q => (q.1.1, stepEval (q.1.1, ⟨q.1.2, q.2.2⟩))
    have hliftCont : Continuous liftStep :=
      (continuous_fst.comp continuous_subtypeVal).prodMk
        (hstepCont.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtypeVal) _)))
    have hDom_eq : Dom_c = Subtype.val '' (liftStep ⁻¹' Dom_r) := by
      ext ⟨p, x⟩
      simp only [Dom_c, Dom_r, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage,
        wordMap, ClopenPartialMap.mem_trans_dom]
      constructor
      · rintro ⟨hx, hnext⟩
        have hxS : x ∈ S0 := hstepDom_eq p ▸ hx
        refine ⟨⟨(p, x), ⟨trivial, hxS⟩⟩, ?_, rfl⟩
        change stepEval (p, ⟨x, hxS⟩) ∈ (wordMap (extendM M A B hAB p.toHomeo) rest).dom.1
        rw [hstepEval_eq p x hx]; exact hnext
      · rintro ⟨⟨⟨p', x'⟩, ⟨_, hxS⟩⟩, hnext, heq⟩
        dsimp only at heq
        have hp' : p' = p := (Prod.mk.inj heq).1
        have hx' : x' = x := (Prod.mk.inj heq).2
        subst p' x'
        have hx : x ∈ (stepMap (extendM M A B hAB p.toHomeo) ℓ).dom.1 :=
          Eq.mp (congrArg (x ∈ ·) (hstepDom_eq p).symm) hxS
        refine ⟨hx, ?_⟩
        rw [← hstepEval_eq p x hx]; exact hnext
    have hDom_c : IsClopen Dom_c := by
      rw [hDom_eq]
      have hpre := hDom_r.preimage hliftCont
      exact ⟨hU0.isClosed.isClosedMap_subtypeVal _ hpre.isClosed,
             hU0.isOpen.isOpenMap_subtypeVal _ hpre.isOpen⟩
    refine ⟨hDom_c, ?_⟩
    have hmap : Continuous (fun q : Dom_c =>
        (⟨(q.1.1, ((stepMap (extendM M A B hAB q.1.1.toHomeo) ℓ).equiv
            ⟨q.1.2, ((ClopenPartialMap.mem_trans_dom _ _ _).mp q.2).1⟩).1),
          ((ClopenPartialMap.mem_trans_dom _ _ _).mp q.2).2⟩ : Dom_r)) := by
      refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtypeVal).prodMk ?_) _
      have hEqFn : (fun q : Dom_c =>
          ((stepMap (extendM M A B hAB q.1.1.toHomeo) ℓ).equiv
            ⟨q.1.2, ((ClopenPartialMap.mem_trans_dom _ _ _).mp q.2).1⟩).1) =
          fun q : Dom_c => stepEval (q.1.1, ⟨q.1.2, hstepDom_eq q.1.1 ▸ ((ClopenPartialMap.mem_trans_dom _ _ _).mp q.2).1⟩) :=
        funext fun q => (hstepEval_eq q.1.1 q.1.2 _).symm
      rw [hEqFn]
      exact hstepCont.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtypeVal) _))
    exact hCont_r.comp hmap

/-- For any fixed word `w` and clopen set `K ⊆ X`, the set of `p : PresHomeo μA μB` such that
no point `x ∈ K` is mapped by `w` into `K` (or fixed by `w`) is OPEN in `PresHomeo μA μB`! -/
theorem isOpen_no_word_fix {X ι Γ : Type*} [MetricSpace X] [CompactSpace X] [AddCommGroup Γ]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ) (w : List (Option ι × Bool)) :
    IsOpen {p : PresHomeo μA μB |
      ∀ (x : X) (hx : x ∈ (wordMap (extendM M A B hAB p.toHomeo) w).dom.1),
        ((wordMap (extendM M A B hAB p.toHomeo) w).equiv ⟨x, hx⟩).1 ≠ x} := by
  rcases wordMap_joint_clopen_cont M A B hAB μA μB w with ⟨hDom, hCont⟩
  let Dom : Set (PresHomeo μA μB × X) :=
    {q | q.2 ∈ (wordMap (extendM M A B hAB q.1.toHomeo) w).dom.1}
  let Bad : Set (PresHomeo μA μB × X) :=
    Subtype.val '' {q : Dom |
      ((wordMap (extendM M A B hAB q.1.1.toHomeo) w).equiv ⟨q.1.2, q.2⟩).1 = q.1.2}
  have hBad_closed : IsClosed Bad := by
    have h0 : IsClosed {q : Dom |
        ((wordMap (extendM M A B hAB q.1.1.toHomeo) w).equiv ⟨q.1.2, q.2⟩).1 = q.1.2} :=
      isClosed_eq hCont (continuous_snd.comp continuous_subtypeVal)
    exact hDom.isClosed.isClosedMap_subtypeVal _ h0
  have hproj_closed : IsClosed (Prod.fst '' Bad) := isClosedMap_fst_of_compactSpace _ hBad_closed
  rw [← isClosed_compl_iff]
  convert hproj_closed using 1
  ext p
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, Set.mem_image, Bad]
  constructor
  · rintro ⟨x, hx, hfix⟩
    exact ⟨(p, x), ⟨⟨(p, x), hx⟩, hfix, rfl⟩, rfl⟩
  · rintro ⟨⟨p', x'⟩, ⟨⟨⟨p'', x''⟩, hx''⟩, hfix, h1⟩, h2⟩
    dsimp only at h1 h2
    have hp1 : p'' = p' := (Prod.mk.inj h1).1
    have hx1 : x'' = x' := (Prod.mk.inj h1).2
    subst p'' x'' p'
    exact ⟨x', hx'', hfix⟩

theorem isOpen_no_word_in_set {X ι Γ : Type*} [MetricSpace X] [CompactSpace X] [AddCommGroup Γ]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ) (w : List (Option ι × Bool))
    {K : Set X} (hK : IsClopen K) :
    IsOpen {p : PresHomeo μA μB |
      ∀ (x : X), x ∈ K → ∀ (hx : x ∈ (wordMap (extendM M A B hAB p.toHomeo) w).dom.1),
        ((wordMap (extendM M A B hAB p.toHomeo) w).equiv ⟨x, hx⟩).1 ∉ K} := by
  rcases wordMap_joint_clopen_cont M A B hAB μA μB w with ⟨hDom, hCont⟩
  let Dom : Set (PresHomeo μA μB × X) :=
    {q | q.2 ∈ (wordMap (extendM M A B hAB q.1.toHomeo) w).dom.1}
  let Bad : Set (PresHomeo μA μB × X) :=
    Subtype.val '' {q : Dom | q.1.2 ∈ K ∧
      ((wordMap (extendM M A B hAB q.1.1.toHomeo) w).equiv ⟨q.1.2, q.2⟩).1 ∈ K}
  have hBad_closed : IsClosed Bad := by
    have h1 : IsClosed {q : Dom | q.1.2 ∈ K} :=
      hK.isClosed.preimage (continuous_snd.comp continuous_subtypeVal)
    have h2 : IsClosed {q : Dom |
        ((wordMap (extendM M A B hAB q.1.1.toHomeo) w).equiv ⟨q.1.2, q.2⟩).1 ∈ K} :=
      hK.isClosed.preimage hCont
    exact hDom.isClosed.isClosedMap_subtypeVal _ (h1.inter h2)
  have hproj_closed : IsClosed (Prod.fst '' Bad) := isClosedMap_fst_of_compactSpace _ hBad_closed
  rw [← isClosed_compl_iff]
  convert hproj_closed using 1
  ext p
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, Set.mem_image, Bad]
  constructor
  · rintro ⟨x, hxK, hx, hfxK⟩
    exact ⟨(p, x), ⟨⟨(p, x), hx⟩, ⟨hxK, hfxK⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨p', x'⟩, ⟨⟨⟨p'', x''⟩, hx''⟩, ⟨hxK, hfxK⟩, h1⟩, h2⟩
    dsimp only at h1 h2
    have hp1 : p'' = p' := (Prod.mk.inj h1).1
    have hx1 : x'' = x' := (Prod.mk.inj h1).2
    subst p'' x'' p'
    exact ⟨x', hxK, hx'', hfxK⟩

/-- All words over a finite alphabet `α` of length at most `n` form a finite set. -/
theorem finite_words_len_le {α : Type*} [Fintype α] (n : ℕ) :
    {w : List α | w.length ≤ n}.Finite := by
  induction n with
  | zero =>
    have h : {w : List α | w.length ≤ 0} = {[]} := by ext w; simp
    rw [h]; exact Set.finite_singleton []
  | succ n ih =>
    have h : {w : List α | w.length ≤ n + 1} =
        {[]} ∪ ⋃ a : α, (List.cons a) '' {w : List α | w.length ≤ n} := by
      ext w
      cases w with
      | nil => simp
      | cons a rest => simp
    rw [h]
    exact (Set.finite_singleton []).union (Set.finite_iUnion fun a => ih.image _)

/-- The condition of having no reduced cycles of length `1 ≤ |w| ≤ n`. -/
def NoCyclesUpTo {X ι Γ : Type*} [TopologicalSpace X] [AddCommGroup Γ]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ) (n : ℕ) (p : PresHomeo μA μB) : Prop :=
  ∀ w : List (Option ι × Bool), w ≠ [] → w.length ≤ n → IsReduced w →
    ∀ (x : X) (hx : x ∈ (wordMap (extendM M A B hAB p.toHomeo) w).dom.1),
      ((wordMap (extendM M A B hAB p.toHomeo) w).equiv ⟨x, hx⟩).1 ≠ x

theorem isOpen_noCyclesUpTo {X ι Γ : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] [AddCommGroup Γ]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ) (n : ℕ) :
    IsOpen {p : PresHomeo μA μB | NoCyclesUpTo M A B hAB μA μB n p} := by
  let S : Set (List (Option ι × Bool)) := {w | w ≠ [] ∧ w.length ≤ n ∧ IsReduced w}
  have hSfin : S.Finite := (finite_words_len_le n).subset (fun w hw => hw.2.1)
  have hEq : {p : PresHomeo μA μB | NoCyclesUpTo M A B hAB μA μB n p} =
      ⋂ w ∈ S, {p : PresHomeo μA μB |
        ∀ (x : X) (hx : x ∈ (wordMap (extendM M A B hAB p.toHomeo) w).dom.1),
          ((wordMap (extendM M A B hAB p.toHomeo) w).equiv ⟨x, hx⟩).1 ≠ x} := by
    ext p; simp [NoCyclesUpTo, S]
  rw [hEq]
  exact hSfin.isOpen_biInter fun w _ => isOpen_no_word_fix M A B hAB μA μB w

/-- Helper: every single letter has disjoint domain and range, so `NoCyclesUpTo 1` always holds. -/
theorem noCyclesUpTo_one {X ι Γ : Type*} [TopologicalSpace X] [AddCommGroup Γ]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ) (p : PresHomeo μA μB) :
    NoCyclesUpTo M A B hAB μA μB 1 p := by
  intro w hne hlen _ x hx hfix
  cases w with
  | nil => exact hne rfl
  | cons ℓ rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB p.toHomeo) ℓ)
        (ClopenPartialMap.refl X) x).mp hx
      have hdisj : Disjoint (stepMap (extendM M A B hAB p.toHomeo) ℓ).dom.1
          (stepMap (extendM M A B hAB p.toHomeo) ℓ).rng.1 := by
        rcases ℓ with ⟨_ | i, _ | _⟩
        · exact hAB
        · exact hAB.symm
        · exact (M i).disj
        · exact (M i).disj.symm
      exact Set.disjoint_left.mp hdisj h1.1 (hfix ▸ ((stepMap _ ℓ).equiv ⟨x, h1.1⟩).2)

end BaireCompletion
end Paper3
