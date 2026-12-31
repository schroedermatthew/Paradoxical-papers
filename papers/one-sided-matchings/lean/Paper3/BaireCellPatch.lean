import Paper3.PresHomeoOpen
import Paper3.CycleReduction

/-!
# Paper 3, Appendix B.1: Reconnecting one cell `Uk ↔ Vk` while avoiding short remaining paths

Constructs `dense_noCyclesUpTo_cellPatch`: perturbs `g` inside `Uk ↔ Vk` by `< stepRadius`
while fixing `g` outside `Uk` and avoiding every nonempty reduced remaining path of length
`≤ m + 1` in `deleteCellM`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-- Perturb `g` inside `Uk ↔ Vk` by `< stepRadius`, keeping `g' '' Uk = Vk` and fixing `g`
outside `Uk`, so that `g'` avoids every nonempty reduced walk of length `≤ m + 1` in
`deleteCellM M A B hAB g.toHomeo Uk`. -/
theorem dense_noCyclesUpTo_cellPatch {X ι Γ : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] [AddCommGroup Γ]
    (M : ι → NamedMatching X)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    [CompactSpace A.1] [CompactSpace B.1]
    (hCA : IsCantor A.1) (hCB : IsCantor B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ)
    (hμA : μA.Filling) (hμB : μB.Filling)
    (m : ℕ) (Uk : {S : Set A.1 // IsClopen S}) (hUkne : Uk.1.Nonempty)
    (Vk : {S : Set B.1 // IsClopen S})
    (g : PresHomeo μA μB) (hgUk : g.toHomeo '' Uk.1 = Vk.1)
    {stepRadius : ℝ} (hstepRadius : 0 < stepRadius) :
    ∃ g' : PresHomeo μA μB,
      dist g' g < stepRadius ∧
      g'.toHomeo '' Uk.1 = Vk.1 ∧
      (∀ a : A.1, a ∉ Uk.1 → g'.toHomeo a = g.toHomeo a) ∧
      (∀ (w : List (Option ι × Bool)), w ≠ [] → w.length ≤ m + 1 → IsReduced w →
        ∀ (a : A.1) (_ha : a ∈ Uk.1)
          (hdom : a.1 ∈ (wordMap (deleteCellM M A B hAB g.toHomeo Uk) w).dom.1),
          ((wordMap (deleteCellM M A B hAB g.toHomeo Uk) w).equiv ⟨a.1, hdom⟩).1 ≠ (g'.toHomeo a).1) := by
  let gk : Uk.1 ≃ₜ Vk.1 :=
    { toFun := fun a => ⟨g.toHomeo a.1, by rw [← hgUk]; exact ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b => ⟨g.toHomeo.symm b.1, by
        have hb : b.1 ∈ g.toHomeo '' Uk.1 := by rw [hgUk]; exact b.2
        rcases hb with ⟨a, ha, hEq⟩
        rwa [← hEq, g.toHomeo.symm_apply_apply]⟩
      left_inv := fun a => by ext; simp
      right_inv := fun b => by ext; simp
      continuous_toFun := Continuous.subtype_mk (g.toHomeo.continuous.comp continuous_subtypeVal)
        (fun a => by rw [← hgUk]; exact ⟨a.1, a.2, rfl⟩)
      continuous_invFun := Continuous.subtype_mk (g.toHomeo.symm.continuous.comp continuous_subtypeVal)
        (fun b => by
          have hb : b.1 ∈ g.toHomeo '' Uk.1 := by rw [hgUk]; exact b.2
          rcases hb with ⟨a, ha, hEq⟩
          dsimp only [Function.comp_apply]
          rwa [← hEq, g.toHomeo.symm_apply_apply]) }
  have hgk_pres : (μA.restrict Uk.1 Uk.2).Preserves (μB.restrict Vk.1 Vk.2) gk := by
    intro E
    let E' : {S : Set A.1 // IsClopen S} :=
      ⟨Subtype.val '' E.1, ⟨Uk.2.isClosed.isClosedMap_subtypeVal _ E.2.isClosed,
        Uk.2.isOpen.isOpenMap_subtypeVal _ E.2.isOpen⟩⟩
    have himg : Subtype.val '' (gk '' E.1) = g.toHomeo '' E'.1 := by
      ext b; constructor
      · rintro ⟨_, ⟨a, haE, rfl⟩, rfl⟩; exact ⟨a.1, ⟨a, haE, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, haE, rfl⟩, rfl⟩; exact ⟨gk a, ⟨a, haE, rfl⟩, rfl⟩
    change μB.val ⟨Subtype.val '' (gk '' E.1), _⟩ = μA.val E'
    exact (μB.val_eq_of_eq _ ⟨g.toHomeo.isClosedMap _ E'.2.isClosed,
      g.toHomeo.isOpenMap _ E'.2.isOpen⟩ himg).trans (g.preserves E')
  let RemWords : Finset (List (Option ι × Bool)) :=
    ((finite_words_len_le (m + 1)).subset (fun w hw => hw.2.1) :
      {w : List (Option ι × Bool) | w ≠ [] ∧ w.length ≤ m + 1 ∧ IsReduced w}.Finite).toFinset
  let eqvW : Fin RemWords.card ≃ {w // w ∈ RemWords} := RemWords.equivFin.symm
  let Mdel := deleteCellM M A B hAB g.toHomeo Uk
  let forbMap (idx : Fin RemWords.card) : ClopenPartialMap Uk.1 Vk.1 :=
    let φ := wordMap Mdel (eqvW idx).1
    let D : Set Uk.1 := {a | ∃ ha : a.1.1 ∈ φ.dom.1, (φ.equiv ⟨a.1.1, ha⟩).1 ∈ Subtype.val '' Vk.1}
    let R : Set Vk.1 := {b | ∃ hb : b.1.1 ∈ φ.rng.1, (φ.equiv.symm ⟨b.1.1, hb⟩).1 ∈ Subtype.val '' Uk.1}
    have hUkX : IsClopen (Subtype.val '' Uk.1 : Set X) :=
      ⟨A.2.isClosed.isClosedMap_subtypeVal _ Uk.2.isClosed,
       A.2.isOpen.isOpenMap_subtypeVal _ Uk.2.isOpen⟩
    have hVkX : IsClopen (Subtype.val '' Vk.1 : Set X) :=
      ⟨B.2.isClosed.isClosedMap_subtypeVal _ Vk.2.isClosed,
       B.2.isOpen.isOpenMap_subtypeVal _ Vk.2.isOpen⟩
    have hDcl : IsClopen D := by
      have hEq : D = (Subtype.val ∘ Subtype.val) ⁻¹'
          (Subtype.val '' (φ.equiv ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' Vk.1)))) := by
        ext a
        simp only [D, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Subtype.exists]
        exact ⟨fun ⟨ha, hfa⟩ => ⟨a.1.1, ha, hfa, rfl⟩,
          fun ⟨x, hx, hfx, hxa⟩ => ⟨hxa ▸ hx, by subst hxa; exact hfx⟩⟩
      rw [hEq]
      have h0 : IsClopen (φ.equiv ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' Vk.1))) :=
        (hVkX.preimage continuous_subtypeVal).preimage φ.equiv.continuous
      exact IsClopen.preimage
        ⟨φ.dom.2.isClosed.isClosedMap_subtypeVal _ h0.isClosed,
         φ.dom.2.isOpen.isOpenMap_subtypeVal _ h0.isOpen⟩
        (continuous_subtypeVal.comp continuous_subtypeVal)
    have hRcl : IsClopen R := by
      have hEq : R = (Subtype.val ∘ Subtype.val) ⁻¹'
          (Subtype.val '' (φ.equiv.symm ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' Uk.1)))) := by
        ext b
        simp only [R, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Subtype.exists]
        exact ⟨fun ⟨hb, hfb⟩ => ⟨b.1.1, hb, hfb, rfl⟩,
          fun ⟨y, hy, hfy, hyb⟩ => ⟨hyb ▸ hy, by subst hyb; exact hfy⟩⟩
      rw [hEq]
      have h0 : IsClopen (φ.equiv.symm ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' Uk.1))) :=
        (hUkX.preimage continuous_subtypeVal).preimage φ.equiv.symm.continuous
      exact IsClopen.preimage
        ⟨φ.rng.2.isClosed.isClosedMap_subtypeVal _ h0.isClosed,
         φ.rng.2.isOpen.isOpenMap_subtypeVal _ h0.isOpen⟩
        (continuous_subtypeVal.comp continuous_subtypeVal)
    { dom := ⟨D, hDcl⟩
      rng := ⟨R, hRcl⟩
      equiv :=
        { toFun := fun ⟨a, haD⟩ =>
            have hbB : (φ.equiv ⟨a.1.1, haD.1⟩).1 ∈ B.1 := by rcases haD.2 with ⟨b, _, hEq⟩; exact hEq ▸ b.2
            have hbV : (⟨(φ.equiv ⟨a.1.1, haD.1⟩).1, hbB⟩ : B.1) ∈ Vk.1 := by
              rcases haD.2 with ⟨b, hb, hEq⟩
              exact (Subtype.ext hEq.symm : (⟨(φ.equiv ⟨a.1.1, haD.1⟩).1, hbB⟩ : B.1) = b) ▸ hb
            ⟨⟨⟨(φ.equiv ⟨a.1.1, haD.1⟩).1, hbB⟩, hbV⟩,
              ⟨(φ.equiv ⟨a.1.1, haD.1⟩).2, ⟨a.1, a.2, by simp⟩⟩⟩
          invFun := fun ⟨b, hbR⟩ =>
            have haA : (φ.equiv.symm ⟨b.1.1, hbR.1⟩).1 ∈ A.1 := by rcases hbR.2 with ⟨a, _, hEq⟩; exact hEq ▸ a.2
            have haU : (⟨(φ.equiv.symm ⟨b.1.1, hbR.1⟩).1, haA⟩ : A.1) ∈ Uk.1 := by
              rcases hbR.2 with ⟨a, ha, hEq⟩
              exact (Subtype.ext hEq.symm : (⟨(φ.equiv.symm ⟨b.1.1, hbR.1⟩).1, haA⟩ : A.1) = a) ▸ ha
            ⟨⟨⟨(φ.equiv.symm ⟨b.1.1, hbR.1⟩).1, haA⟩, haU⟩,
              ⟨(φ.equiv.symm ⟨b.1.1, hbR.1⟩).2, ⟨b.1, b.2, by simp⟩⟩⟩
          left_inv := fun ⟨a, haD⟩ => by ext; simp
          right_inv := fun ⟨b, hbR⟩ => by ext; simp
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
            have h1 : Continuous (fun z : D => (⟨z.1.1.1, z.2.1⟩ : φ.dom.1)) :=
              Continuous.subtype_mk (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)) _
            exact continuous_subtypeVal.comp (φ.equiv.continuous.comp h1)
          continuous_invFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
            have h1 : Continuous (fun z : R => (⟨z.1.1.1, z.2.1⟩ : φ.rng.1)) :=
              Continuous.subtype_mk (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)) _
            exact continuous_subtypeVal.comp (φ.equiv.symm.continuous.comp h1) } }
  have hVkne : Vk.1.Nonempty := hgUk ▸ hUkne.image g.toHomeo
  obtain ⟨hk_new, hhk_pres, hhk_av, hhk_d1, hhk_d2⟩ :=
    Filling.exists_presHomeo_avoiding_near
      (isCantor_of_isClopen hCA Uk.2 hUkne)
      (isCantor_of_isClopen hCB Vk.2 hVkne)
      (hμA.restrict Uk.1 Uk.2) (hμB.restrict Vk.1 Vk.2)
      gk hgk_pres (half_pos hstepRadius) forbMap
  let partA : Bool → {S : Set A.1 // IsClopen S} := fun b => if b then Uk else ⟨Uk.1ᶜ, Uk.2.compl⟩
  let partB : Bool → {S : Set B.1 // IsClopen S} := fun b => if b then Vk else ⟨Vk.1ᶜ, Vk.2.compl⟩
  have hdisj_pA : Pairwise fun b₁ b₂ => Disjoint (partA b₁).1 (partA b₂).1 := fun b₁ b₂ h => by
    cases b₁ <;> cases b₂ <;> first | exact (h rfl).elim | exact disjoint_compl_left | exact disjoint_compl_right
  have hdisj_pB : Pairwise fun b₁ b₂ => Disjoint (partB b₁).1 (partB b₂).1 := fun b₁ b₂ h => by
    cases b₁ <;> cases b₂ <;> first | exact (h rfl).elim | exact disjoint_compl_left | exact disjoint_compl_right
  have hcov_pA : (⋃ b : Bool, (partA b).1) = Set.univ := by ext a; simp [partA]; exact (Classical.em _).symm
  have hcov_pB : (⋃ b : Bool, (partB b).1) = Set.univ := by ext b; simp [partB]; exact (Classical.em _).symm
  let g_out : (Uk.1ᶜ : Set A.1) ≃ₜ (Vk.1ᶜ : Set B.1) :=
    { toFun := fun ⟨a, ha⟩ => ⟨g.toHomeo a, fun hb => by
        rw [← hgUk] at hb; rcases hb with ⟨a', ha', hEq⟩; exact ha (g.toHomeo.injective hEq ▸ ha')⟩
      invFun := fun ⟨b, hb⟩ => ⟨g.toHomeo.symm b, fun ha =>
        hb (hgUk ▸ ⟨g.toHomeo.symm b, ha, g.toHomeo.apply_symm_apply b⟩)⟩
      left_inv := fun a => by ext; simp
      right_inv := fun b => by ext; simp
      continuous_toFun := Continuous.subtype_mk (g.toHomeo.continuous.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (g.toHomeo.symm.continuous.comp continuous_subtypeVal) _ }
  have hg_out_pres : (μA.restrict Uk.1ᶜ Uk.2.compl).Preserves (μB.restrict Vk.1ᶜ Vk.2.compl) g_out := by
    intro E
    let E' : {S : Set A.1 // IsClopen S} :=
      ⟨Subtype.val '' E.1, ⟨Uk.2.compl.isClosed.isClosedMap_subtypeVal _ E.2.isClosed,
        Uk.2.compl.isOpen.isOpenMap_subtypeVal _ E.2.isOpen⟩⟩
    have himg : Subtype.val '' (g_out '' E.1) = g.toHomeo '' E'.1 := by
      ext b; constructor
      · rintro ⟨_, ⟨a, haE, rfl⟩, rfl⟩; exact ⟨a.1, ⟨a, haE, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, haE, rfl⟩, rfl⟩; exact ⟨g_out a, ⟨a, haE, rfl⟩, rfl⟩
    change μB.val ⟨Subtype.val '' (g_out '' E.1), _⟩ = μA.val E'
    exact (μB.val_eq_of_eq _ ⟨g.toHomeo.isClosedMap _ E'.2.isClosed,
      g.toHomeo.isOpenMap _ E'.2.isOpen⟩ himg).trans (g.preserves E')
  let pieces : ∀ b : Bool, (partA b).1 ≃ₜ (partB b).1
    | true => hk_new
    | false => g_out
  let g'_homeo : A.1 ≃ₜ B.1 := patchHomeo partA partB hdisj_pA hdisj_pB hcov_pA hcov_pB pieces
  have hg'_pres : μA.Preserves μB g'_homeo :=
    patchHomeo_preserves partA partB hdisj_pA hdisj_pB hcov_pA hcov_pB pieces fun b => by
      cases b; exact hg_out_pres; exact hhk_pres
  let g' : PresHomeo μA μB := PresHomeo.ofHomeo g'_homeo hg'_pres
  have hg'_in : ∀ (a : A.1) (ha : a ∈ Uk.1), g'.toHomeo a = (hk_new ⟨a, ha⟩).1 := fun a ha =>
    patchHomeo_apply partA partB hdisj_pA hdisj_pB hcov_pA hcov_pB pieces (i := true) ha
  have hg'_out : ∀ (a : A.1), a ∉ Uk.1 → g'.toHomeo a = g.toHomeo a := fun a ha =>
    patchHomeo_apply partA partB hdisj_pA hdisj_pB hcov_pA hcov_pB pieces (i := false) ha
  have hg'_symm_in : ∀ (b : B.1) (hb : b ∈ Vk.1), g'.toHomeo.symm b = (hk_new.symm ⟨b, hb⟩).1 := fun b hb => by
    apply g'.toHomeo.injective
    rw [g'.toHomeo.apply_symm_apply, hg'_in _ (hk_new.symm ⟨b, hb⟩).2]
    exact (congrArg Subtype.val (hk_new.apply_symm_apply ⟨b, hb⟩)).symm
  have hg'_symm_out : ∀ (b : B.1), b ∉ Vk.1 → g'.toHomeo.symm b = g.toHomeo.symm b := fun b hb => by
    apply g'.toHomeo.injective
    rw [g'.toHomeo.apply_symm_apply]
    have ha : g.toHomeo.symm b ∉ Uk.1 := fun h =>
      hb (hgUk ▸ ⟨g.toHomeo.symm b, h, g.toHomeo.apply_symm_apply b⟩)
    rw [hg'_out _ ha, g.toHomeo.apply_symm_apply]
  have hg'_dist : dist g' g < stepRadius := by
    change max (dist g'.1.1 g.1.1) (dist g'.1.2 g.1.2) < stepRadius
    refine max_lt ?_ ?_
    · rw [ContinuousMap.dist_lt_iff hstepRadius]
      intro a
      by_cases ha : a ∈ Uk.1
      · change dist (g'.toHomeo a) (g.toHomeo a) < stepRadius
        rw [hg'_in a ha]
        exact (hhk_d1 ⟨a, ha⟩).trans (half_lt_self hstepRadius)
      · change dist (g'.toHomeo a) (g.toHomeo a) < stepRadius
        rw [hg'_out a ha, dist_self]; exact hstepRadius
    · rw [ContinuousMap.dist_lt_iff hstepRadius]
      intro b
      by_cases hb : b ∈ Vk.1
      · change dist (g'.toHomeo.symm b) (g.toHomeo.symm b) < stepRadius
        rw [hg'_symm_in b hb]
        exact (hhk_d2 ⟨b, hb⟩).trans (half_lt_self hstepRadius)
      · change dist (g'.toHomeo.symm b) (g.toHomeo.symm b) < stepRadius
        rw [hg'_symm_out b hb, dist_self]; exact hstepRadius
  have hg'_Uk : g'.toHomeo '' Uk.1 = Vk.1 := by
    ext b; simp only [Set.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; rw [hg'_in a ha]; exact (hk_new ⟨a, ha⟩).2
    · intro hb; exact ⟨(hk_new.symm ⟨b, hb⟩).1, (hk_new.symm ⟨b, hb⟩).2,
        by rw [hg'_in _ (hk_new.symm ⟨b, hb⟩).2]; exact congrArg Subtype.val (hk_new.apply_symm_apply ⟨b, hb⟩)⟩
  refine ⟨g', hg'_dist, hg'_Uk, hg'_out, fun w hwne hwlen hwred a ha hdom hEq => ?_⟩
  have hw_mem : w ∈ RemWords := by
    simp only [RemWords, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hwne, hwlen, hwred⟩
  let idx : Fin RemWords.card := eqvW.symm ⟨w, hw_mem⟩
  have hidx_eq : (eqvW idx).1 = w := by simp [idx]
  let a_uk : Uk.1 := ⟨a, ha⟩
  have ha_dom1 : a_uk.1.1 ∈ (wordMap Mdel (eqvW idx).1).dom.1 := by rw [hidx_eq]; exact hdom
  have hval : ((wordMap Mdel (eqvW idx).1).equiv ⟨a_uk.1.1, ha_dom1⟩).1 = (g'.toHomeo a).1 :=
    (wordMap_cast Mdel hidx_eq ha_dom1 hdom).trans hEq
  have hy0V : g'.toHomeo a ∈ Vk.1 := hg'_Uk ▸ ⟨a, ha, rfl⟩
  have ha_dom : a_uk ∈ (forbMap idx).dom.1 := ⟨ha_dom1, by rw [hval]; exact ⟨g'.toHomeo a, hy0V, rfl⟩⟩
  have hhit_av : (hk_new a_uk).1 = (((forbMap idx).equiv ⟨a_uk, ha_dom⟩).1).1 := by
    apply Subtype.ext
    have h1' : (hk_new a_uk).1.1 = (g'.toHomeo a).1 := congrArg Subtype.val (hg'_in a ha).symm
    exact h1'.trans hval.symm
  exact hhk_av idx a_uk ha_dom (Subtype.ext hhit_av)

end BaireCompletion
end Paper3
