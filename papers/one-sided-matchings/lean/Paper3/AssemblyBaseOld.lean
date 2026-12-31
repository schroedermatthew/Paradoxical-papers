import Paper3.AssemblyBaseForest

/-!
# Paper 3, §7.1: Acyclicity of `baseM` on old partial forests and central space `Q₀ ⊕ Q₁`
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

section ConcreteAssembly

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

/-- No nonempty reduced closed walk in `baseM` starts in `OldSpace`. -/
theorem isForestFamily_baseM_old {P : Type} [TopologicalSpace P] (L_Q : P ≃ₜ P)
    (w : List (BaseIdx d × Bool)) (hwne : w ≠ []) (hwred : IsReduced w)
    (x : OldSpace hd hm aT0 aT1 aU0 aU1 g)
    (hx : Sum.inl x ∈ (wordMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) w).dom.1) :
    ((wordMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) w).equiv ⟨Sum.inl x, hx⟩).1 ≠ Sum.inl x := by
  let M := baseM hd hm aT0 aT1 aU0 aU1 g L_Q
  intro hfix
  -- so `w` must END at `R₁`/`R₀ ≠ Sum.inl x`!
  have hstay : ∀ (u : List (BaseIdx d × Bool)) (y : OldSpace hd hm aT0 aT1 aU0 aU1 g)
      (hy : Sum.inl y ∈ (wordMap M u).dom.1), IsReduced u →
      (∃ z : OldSpace hd hm aT0 aT1 aU0 aU1 g, ((wordMap M u).equiv ⟨Sum.inl y, hy⟩).1 = Sum.inl z) →
      match y with
      | Sum.inl (Sum.inl _) => ∀ ℓ ∈ u, ∃ c, ℓ.1 = BaseIdx.oldT0 c
      | Sum.inl (Sum.inr _) => ∀ ℓ ∈ u, ∃ c, ℓ.1 = BaseIdx.oldT1 c
      | Sum.inr (Sum.inl _) => ∀ ℓ ∈ u, ∃ c, ℓ.1 = BaseIdx.oldU0 c
      | Sum.inr (Sum.inr _) => ∀ ℓ ∈ u, ∃ c, ℓ.1 = BaseIdx.oldU1 c := by
    intro u
    induction u with
    | nil =>
      intro y _ _ _
      rcases y with (y | y) | (y | y) <;> intro ℓ h <;> cases h
    | cons ℓ rest ih =>
      intro y hy hred ⟨z, hz⟩
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ) (wordMap M rest) (Sum.inl y)).mp hy
      -- Rule out `qId`, `qRot`, and any `term0`/`term1` step (which lands in `R₁`/`R₀` and either ends there or contradicts `hred`)!
      have hnot_term : ℓ.1 ≠ BaseIdx.term0 ∧ ℓ.1 ≠ BaseIdx.term1 := by
        constructor
        · intro ht0
          cases hb : ℓ.2
          · have hℓ : ℓ = (BaseIdx.term0, false) := Prod.ext ht0 hb
            have hdom' : Sum.inl y ∈ (M BaseIdx.term0).dom.1 := by
              have h1a := h1.1; rw [hℓ] at h1a; exact h1a
            rcases hdom' with ⟨t, _, htEq⟩
            have himg : ((stepMap M ℓ).equiv ⟨Sum.inl y, h1.1⟩).1 = (embR1 hd hm aT0 aT1 aU0 aU1 g).toFun t := by
              have hcast : ∀ (a : BaseIdx d × Bool) (v : AssembledV hd hm aT0 aT1 aU0 aU1 g P),
                  a = (BaseIdx.term0, false) → v = (embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t →
                  ∀ (h' : v ∈ (stepMap M a).dom.1),
                    ((stepMap M a).equiv ⟨v, h'⟩).1 = (embR1 hd hm aT0 aT1 aU0 aU1 g).toFun t := by
                rintro _ _ rfl rfl h'
                exact ClopenEmb.matching_apply (embOld0 hd hm aT0 aT1 aU0 aU1 g) (embR1 hd hm aT0 aT1 aU0 aU1 g)
                  ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
                  (Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨t | t, _, rfl⟩ <;> rcases h2 with ⟨_, _, h⟩ <;> cases h)
                  (Homeomorph.refl _) ⟨t, trivial⟩ h'
              exact hcast ℓ (Sum.inl y) hℓ htEq.symm h1.1
            cases rest with
            | nil =>
              have : ((wordMap M [ℓ]).equiv ⟨Sum.inl y, hy⟩).1 = (embR1 hd hm aT0 aT1 aU0 aU1 g).toFun t := himg
              rw [hz] at this; cases this
            | cons ℓ' tail =>
              have hdom2 : (embR1 hd hm aT0 aT1 aU0 aU1 g).toFun t ∈ (stepMap M ℓ').dom.1 :=
                himg ▸ ((ClopenPartialMap.mem_trans_dom (stepMap M ℓ') (wordMap M tail) _).mp h1.2).1
              exact hred.1 ((baseM_leaf_R1 hd hm aT0 aT1 aU0 aU1 g L_Q ℓ' t hdom2).trans (by rw [hℓ]; rfl))
          · have hℓ : ℓ = (BaseIdx.term0, true) := Prod.ext ht0 hb
            have h1a := h1.1; rw [hℓ] at h1a; rcases h1a with ⟨_, _, h⟩; cases h
        · intro ht1
          cases hb : ℓ.2
          · have hℓ : ℓ = (BaseIdx.term1, false) := Prod.ext ht1 hb
            have h1a := h1.1; rw [hℓ] at h1a; rcases h1a with ⟨_, _, h⟩; cases h
          · have hℓ : ℓ = (BaseIdx.term1, true) := Prod.ext ht1 hb
            have hdom' : Sum.inl y ∈ (M BaseIdx.term1).rng.1 := by
              have h1a := h1.1; rw [hℓ] at h1a; exact h1a
            rcases hdom' with ⟨t, _, htEq⟩
            have himg : ((stepMap M ℓ).equiv ⟨Sum.inl y, h1.1⟩).1 = (embR0 hd hm aT0 aT1 aU0 aU1 g).toFun t := by
              have hcast : ∀ (a : BaseIdx d × Bool) (v : AssembledV hd hm aT0 aT1 aU0 aU1 g P),
                  a = (BaseIdx.term1, true) → v = (embOld1 hd hm aT0 aT1 aU0 aU1 g).toFun t →
                  ∀ (h' : v ∈ (stepMap M a).dom.1),
                    ((stepMap M a).equiv ⟨v, h'⟩).1 = (embR0 hd hm aT0 aT1 aU0 aU1 g).toFun t := by
                rintro _ _ rfl rfl h'
                exact ClopenEmb.matching_symm_apply (embR0 hd hm aT0 aT1 aU0 aU1 g) (embOld1 hd hm aT0 aT1 aU0 aU1 g)
                  ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
                  (Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨t | t, _, h⟩ <;> cases h)
                  (Homeomorph.refl _) ⟨t, trivial⟩ h'
              exact hcast ℓ (Sum.inl y) hℓ htEq.symm h1.1
            cases rest with
            | nil =>
              have : ((wordMap M [ℓ]).equiv ⟨Sum.inl y, hy⟩).1 = (embR0 hd hm aT0 aT1 aU0 aU1 g).toFun t := himg
              rw [hz] at this; cases this
            | cons ℓ' tail =>
              have hdom2 : (embR0 hd hm aT0 aT1 aU0 aU1 g).toFun t ∈ (stepMap M ℓ').dom.1 :=
                himg ▸ ((ClopenPartialMap.mem_trans_dom (stepMap M ℓ') (wordMap M tail) _).mp h1.2).1
              exact hred.1 ((baseM_leaf_R0 hd hm aT0 aT1 aU0 aU1 g L_Q ℓ' t hdom2).trans (by rw [hℓ]; rfl))
      have hred_r : IsReduced rest := by cases rest with | nil => trivial | cons _ _ => exact hred.2
      rcases y with (y | y) | (y | y) <;>
      · rcases ℓ with ⟨i, b⟩
        cases i with
        | term0 => exact (hnot_term.1 rfl).elim
        | term1 => exact (hnot_term.2 rfl).elim
        | qId => cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h)
        | qRot => cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h)
        | oldT0 c =>
          first
          | (cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h); done)
          | (have hnext : ∃ y', ((stepMap M (BaseIdx.oldT0 c, b)).equiv ⟨_, h1.1⟩).1 =
                (embT0 hd hm aT0 aT1 aU0 aU1 g).toFun y' := by
              cases b
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embT0 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_apply (embT0 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embT0 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_symm_apply (embT0 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
             obtain ⟨y', hy'⟩ := hnext
             have hy'_dom : (embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y' ∈ (wordMap M rest).dom.1 := hy' ▸ h1.2
             have hih := ih (Sum.inl (Sum.inl y')) hy'_dom hred_r ⟨z, by
               have hsub : (⟨(embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y', hy'_dom⟩ : (wordMap M rest).dom.1) =
                   ⟨((stepMap M (BaseIdx.oldT0 c, b)).equiv ⟨_, h1.1⟩).1, h1.2⟩ := Subtype.ext hy'.symm
               exact (congrArg (fun u => ((wordMap M rest).equiv u).1) hsub).trans hz⟩
             intro ℓ' hℓ'; rcases List.mem_cons.mp hℓ' with rfl | hm'; exact ⟨c, rfl⟩; exact hih ℓ' hm')
        | oldT1 c =>
          first
          | (cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h); done)
          | (have hnext : ∃ y', ((stepMap M (BaseIdx.oldT1 c, b)).equiv ⟨_, h1.1⟩).1 =
                (embT1 hd hm aT0 aT1 aU0 aU1 g).toFun y' := by
              cases b
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embT1 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_apply (embT1 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embT1 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_symm_apply (embT1 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
             obtain ⟨y', hy'⟩ := hnext
             have hy'_dom : (embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y' ∈ (wordMap M rest).dom.1 := hy' ▸ h1.2
             have hih := ih (Sum.inl (Sum.inr y')) hy'_dom hred_r ⟨z, by
               have hsub : (⟨(embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y', hy'_dom⟩ : (wordMap M rest).dom.1) =
                   ⟨((stepMap M (BaseIdx.oldT1 c, b)).equiv ⟨_, h1.1⟩).1, h1.2⟩ := Subtype.ext hy'.symm
               exact (congrArg (fun u => ((wordMap M rest).equiv u).1) hsub).trans hz⟩
             intro ℓ' hℓ'; rcases List.mem_cons.mp hℓ' with rfl | hm'; exact ⟨c, rfl⟩; exact hih ℓ' hm')
        | oldU0 c =>
          first
          | (cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h); done)
          | (have hnext : ∃ y', ((stepMap M (BaseIdx.oldU0 c, b)).equiv ⟨_, h1.1⟩).1 =
                (embU0 hd hm aT0 aT1 aU0 aU1 g).toFun y' := by
              cases b
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embU0 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_apply (embU0 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embU0 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_symm_apply (embU0 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
             obtain ⟨y', hy'⟩ := hnext
             have hy'_dom : (embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y' ∈ (wordMap M rest).dom.1 := hy' ▸ h1.2
             have hih := ih (Sum.inr (Sum.inl y')) hy'_dom hred_r ⟨z, by
               have hsub : (⟨(embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y', hy'_dom⟩ : (wordMap M rest).dom.1) =
                   ⟨((stepMap M (BaseIdx.oldU0 c, b)).equiv ⟨_, h1.1⟩).1, h1.2⟩ := Subtype.ext hy'.symm
               exact (congrArg (fun u => ((wordMap M rest).equiv u).1) hsub).trans hz⟩
             intro ℓ' hℓ'; rcases List.mem_cons.mp hℓ' with rfl | hm'; exact ⟨c, rfl⟩; exact hih ℓ' hm')
        | oldU1 c =>
          first
          | (cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h); done)
          | (have hnext : ∃ y', ((stepMap M (BaseIdx.oldU1 c, b)).equiv ⟨_, h1.1⟩).1 =
                (embU1 hd hm aT0 aT1 aU0 aU1 g).toFun y' := by
              cases b
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embU1 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_apply (embU1 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
              · rcases h1.1 with ⟨a, ha, hEq⟩
                have hya : a = y := (embU1 hd hm aT0 aT1 aU0 aU1 g).inj hEq; subst hya
                exact ⟨_, ClopenEmb.matchingOfColor_symm_apply (embU1 hd hm aT0 aT1 aU0 aU1 g) _ c a ha ⟨a, ha, rfl⟩⟩
             obtain ⟨y', hy'⟩ := hnext
             have hy'_dom : (embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y' ∈ (wordMap M rest).dom.1 := hy' ▸ h1.2
             have hih := ih (Sum.inr (Sum.inr y')) hy'_dom hred_r ⟨z, by
               have hsub : (⟨(embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun y', hy'_dom⟩ : (wordMap M rest).dom.1) =
                   ⟨((stepMap M (BaseIdx.oldU1 c, b)).equiv ⟨_, h1.1⟩).1, h1.2⟩ := Subtype.ext hy'.symm
               exact (congrArg (fun u => ((wordMap M rest).equiv u).1) hsub).trans hz⟩
             intro ℓ' hℓ'; rcases List.mem_cons.mp hℓ' with rfl | hm'; exact ⟨c, rfl⟩; exact hih ℓ' hm')
  have hst := hstay w x hx hwred ⟨x, hfix⟩
  -- Helper: `matchingOfColor e G c` equals lifting `matchingOfColor id G c` via `e`!
  have hlift_col : ∀ {A B I : Type} [TopologicalSpace A] [TopologicalSpace B]
      (e : ClopenEmb A B) (G : ColorGraph A I) (c : I),
      ClopenEmb.matchingOfColor e G c =
        ClopenEmb.matching e e (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).dom
          (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).rng
          (Set.disjoint_image_of_injective e.inj (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).disj)
          (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).equiv := by
    intro A B I _ _ e G c
    refine namedMatching_ext
      (Subtype.ext (by ext b; simp [ClopenEmb.matchingOfColor, ClopenEmb.matching, ClopenEmb.imageClopen, ClopenEmb.id]))
      (Subtype.ext (by ext b; simp [ClopenEmb.matchingOfColor, ClopenEmb.matching, ClopenEmb.imageClopen, ClopenEmb.id]))
      (fun b h1 h2 => ?_)
    rcases h1 with ⟨a, ha, rfl⟩
    have he1 := ClopenEmb.matchingOfColor_apply e G c a ha ⟨a, ha, rfl⟩
    have he2 := ClopenEmb.matching_apply e e (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).dom
      (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).rng
      (Set.disjoint_image_of_injective e.inj (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).disj)
      (ClopenEmb.matchingOfColor (ClopenEmb.id A) G c).equiv ⟨a, ⟨a, ha, rfl⟩⟩ h2
    have he3 := ClopenEmb.matchingOfColor_apply (ClopenEmb.id A) G c a ha ⟨a, ha, rfl⟩
    exact he1.trans (he2.trans (congrArg e.toFun he3)).symm
  rcases x with (x | x) | (x | x)
  · exact isForestFamily_embed_lift (embT0 hd hm aT0 aT1 aU0 aU1 g)
      (fun c => ClopenEmb.matchingOfColor (ClopenEmb.id _) (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph c)
      M BaseIdx.oldT0 (fun _ _ h => by injection h)
      (fun c => hlift_col (embT0 hd hm aT0 aT1 aU0 aU1 g) (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph c)
      (isForestFamily_treeSpec _) w hwne hwred hst x hx hfix
  · exact isForestFamily_embed_lift (embT1 hd hm aT0 aT1 aU0 aU1 g)
      (fun c => ClopenEmb.matchingOfColor (ClopenEmb.id _) (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph c)
      M BaseIdx.oldT1 (fun _ _ h => by injection h)
      (fun c => hlift_col (embT1 hd hm aT0 aT1 aU0 aU1 g) (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph c)
      (isForestFamily_treeSpec _) w hwne hwred hst x hx hfix
  · exact isForestFamily_embed_lift (embU0 hd hm aT0 aT1 aU0 aU1 g)
      (fun c => ClopenEmb.matchingOfColor (ClopenEmb.id _) (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph c)
      M BaseIdx.oldU0 (fun _ _ h => by injection h)
      (fun c => hlift_col (embU0 hd hm aT0 aT1 aU0 aU1 g) (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph c)
      (isForestFamily_treeSpec _) w hwne hwred hst x hx hfix
  · exact isForestFamily_embed_lift (embU1 hd hm aT0 aT1 aU0 aU1 g)
      (fun c => ClopenEmb.matchingOfColor (ClopenEmb.id _) (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph c)
      M BaseIdx.oldU1 (fun _ _ h => by injection h)
      (fun c => hlift_col (embU1 hd hm aT0 aT1 aU0 aU1 g) (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph c)
      (isForestFamily_treeSpec _) w hwne hwred hst x hx hfix


/-- No nonempty reduced closed walk in `baseM` starts in `Q₀ ⊕ Q₁`. -/
theorem isForestFamily_baseM_centerQ {P : Type} [TopologicalSpace P] (L_Q : P ≃ₜ P)
    (haper : ∀ (q : P) (n : ℕ), 0 < n → L_Q^[n] q ≠ q)
    (w : List (BaseIdx d × Bool)) (hwne : w ≠ []) (hwred : IsReduced w)
    (q : P ⊕ P)
    (hx : Sum.inr (Sum.inr q) ∈ (wordMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) w).dom.1) :
    ((wordMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) w).equiv ⟨Sum.inr (Sum.inr q), hx⟩).1 ≠
      Sum.inr (Sum.inr q) := by
  let M := baseM hd hm aT0 aT1 aU0 aU1 g L_Q
  intro hfix
  let embQ : ClopenEmb (P ⊕ P) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
    (ClopenEmb.inr _ _).comp (ClopenEmb.inr _ _)
  have hstayQ : ∀ (u : List (BaseIdx d × Bool)) (q' : P ⊕ P),
      embQ.toFun q' ∈ (wordMap M u).dom.1 → ∀ ℓ ∈ u, ∃ b : Bool, ℓ.1 = if b = false then BaseIdx.qId else BaseIdx.qRot := by
    intro u
    induction u with
    | nil => intro _ _ ℓ h; cases h
    | cons ℓ rest ih =>
      intro q' hq' ℓ' hℓ'
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ) (wordMap M rest) _).mp hq'
      have hQ_step : (∃ b : Bool, ℓ.1 = if b = false then BaseIdx.qId else BaseIdx.qRot) ∧
          ∃ q'' : P ⊕ P, ((stepMap M ℓ).equiv ⟨_, h1.1⟩).1 = embQ.toFun q'' := by
        rcases ℓ with ⟨i, b⟩
        cases i with
        | qId =>
          refine ⟨⟨false, rfl⟩, ?_⟩
          cases b
          · rcases h1.1 with ⟨p, _, hp⟩
            refine ⟨Sum.inr p, ?_⟩
            have hcast : ∀ v, v = (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun p →
                ∀ h' : v ∈ (stepMap M (BaseIdx.qId, false)).dom.1,
                  ((stepMap M (BaseIdx.qId, false)).equiv ⟨v, h'⟩).1 = embQ.toFun (Sum.inr p) := by
              rintro _ rfl h'
              exact ClopenEmb.matching_apply (embQ0 ..) (embQ1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
                (M BaseIdx.qId).disj (Homeomorph.refl _) ⟨p, trivial⟩ h'
            exact hcast _ hp.symm h1.1
          · rcases h1.1 with ⟨p, _, hp⟩
            refine ⟨Sum.inl p, ?_⟩
            have hcast : ∀ v, v = (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun p →
                ∀ h' : v ∈ (stepMap M (BaseIdx.qId, true)).dom.1,
                  ((stepMap M (BaseIdx.qId, true)).equiv ⟨v, h'⟩).1 = embQ.toFun (Sum.inl p) := by
              rintro _ rfl h'
              exact ClopenEmb.matching_symm_apply (embQ0 ..) (embQ1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
                (M BaseIdx.qId).disj (Homeomorph.refl _) ⟨p, trivial⟩ h'
            exact hcast _ hp.symm h1.1
        | qRot =>
          refine ⟨⟨true, rfl⟩, ?_⟩
          cases b
          · rcases h1.1 with ⟨p, _, hp⟩
            refine ⟨Sum.inr (L_Q p), ?_⟩
            have hcast : ∀ v, v = (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun p →
                ∀ h' : v ∈ (stepMap M (BaseIdx.qRot, false)).dom.1,
                  ((stepMap M (BaseIdx.qRot, false)).equiv ⟨v, h'⟩).1 = embQ.toFun (Sum.inr (L_Q p)) := by
              rintro _ rfl h'
              exact ClopenEmb.matching_apply (embQ0 ..) (embQ1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
                (M BaseIdx.qRot).disj _ ⟨p, trivial⟩ h'
            exact hcast _ hp.symm h1.1
          · rcases h1.1 with ⟨p, _, hp⟩
            refine ⟨Sum.inl (L_Q.symm p), ?_⟩
            have hcast : ∀ v, v = (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun p →
                ∀ h' : v ∈ (stepMap M (BaseIdx.qRot, true)).dom.1,
                  ((stepMap M (BaseIdx.qRot, true)).equiv ⟨v, h'⟩).1 = embQ.toFun (Sum.inl (L_Q.symm p)) := by
              rintro _ rfl h'
              exact ClopenEmb.matching_symm_apply (embQ0 ..) (embQ1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
                (M BaseIdx.qRot).disj _ ⟨p, trivial⟩ h'
            exact hcast _ hp.symm h1.1
        | oldT0 _ => cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h)
        | oldT1 _ => cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h)
        | oldU0 _ => cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h)
        | oldU1 _ => cases b <;> (rcases h1.1 with ⟨_, _, h⟩; cases h)
        | term0 => cases b <;> (rcases h1.1 with ⟨a, _, h⟩; first | cases h | (rcases a with a | a <;> cases h))
        | term1 => cases b <;> (rcases h1.1 with ⟨a, _, h⟩; first | cases h | (rcases a with a | a <;> cases h))
      rcases List.mem_cons.mp hℓ' with rfl | hmem
      · exact hQ_step.1
      · obtain ⟨q'', hq''⟩ := hQ_step.2
        exact ih q'' (hq'' ▸ h1.2) ℓ' hmem
  let fRot : (⟨Set.univ, isClopen_univ⟩ : {S : Set P // IsClopen S}).1 ≃ₜ
      (⟨Set.univ, isClopen_univ⟩ : {S : Set P // IsClopen S}).1 :=
    { toFun := fun x => ⟨L_Q x.1, trivial⟩, invFun := fun y => ⟨L_Q.symm y.1, trivial⟩,
      left_inv := fun x => Subtype.ext (L_Q.left_inv x.1), right_inv := fun y => Subtype.ext (L_Q.right_inv y.1),
      continuous_toFun := Continuous.subtype_mk (L_Q.continuous.comp continuous_subtypeVal) _,
      continuous_invFun := Continuous.subtype_mk (L_Q.symm.continuous.comp continuous_subtypeVal) _ }
  let MQ : Bool → NamedMatching (P ⊕ P) := fun b =>
    let e0 := ClopenEmb.inl P P; let e1 := ClopenEmb.inr P P
    let U : {S : Set P // IsClopen S} := ⟨Set.univ, isClopen_univ⟩
    have hdj : Disjoint (e0.imageClopen U).1 (e1.imageClopen U).1 :=
      Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    if b = false then ClopenEmb.matching e0 e1 U U hdj (Homeomorph.refl _)
    else ClopenEmb.matching e0 e1 U U hdj fRot
  have hmatchQ : ∀ b : Bool, M (if b = false then BaseIdx.qId else BaseIdx.qRot) =
      ClopenEmb.matching embQ embQ (MQ b).dom (MQ b).rng
        (Set.disjoint_image_of_injective embQ.inj (MQ b).disj) (MQ b).equiv := by
    intro b
    refine namedMatching_ext
      (Subtype.ext (by
        cases b
        · ext z
          exact ⟨fun ⟨p, _, hp⟩ => ⟨Sum.inl p, ⟨p, trivial, rfl⟩, hp⟩,
                 fun ⟨_, ⟨p, _, rfl⟩, hp⟩ => ⟨p, trivial, hp⟩⟩
        · ext z
          exact ⟨fun ⟨p, _, hp⟩ => ⟨Sum.inl p, ⟨p, trivial, rfl⟩, hp⟩,
                 fun ⟨_, ⟨p, _, rfl⟩, hp⟩ => ⟨p, trivial, hp⟩⟩))
      (Subtype.ext (by
        cases b
        · ext z
          exact ⟨fun ⟨p, _, hp⟩ => ⟨Sum.inr p, ⟨p, trivial, rfl⟩, hp⟩,
                 fun ⟨_, ⟨p, _, rfl⟩, hp⟩ => ⟨p, trivial, hp⟩⟩
        · ext z
          exact ⟨fun ⟨p, _, hp⟩ => ⟨Sum.inr p, ⟨p, trivial, rfl⟩, hp⟩,
                 fun ⟨_, ⟨p, _, rfl⟩, hp⟩ => ⟨p, trivial, hp⟩⟩))
      (fun z h1 h2 => ?_)
    cases b with
    | false =>
      rcases h1 with ⟨p, _, rfl⟩
      have he1 := ClopenEmb.matching_apply (embQ0 hd hm aT0 aT1 aU0 aU1 g) (embQ1 hd hm aT0 aT1 aU0 aU1 g)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩ (M BaseIdx.qId).disj (Homeomorph.refl _) ⟨p, trivial⟩ ⟨p, trivial, rfl⟩
      have he2 := ClopenEmb.matching_apply embQ embQ (MQ false).dom (MQ false).rng
        (Set.disjoint_image_of_injective embQ.inj (MQ false).disj) (MQ false).equiv ⟨Sum.inl p, ⟨p, trivial, rfl⟩⟩ h2
      have he3 := ClopenEmb.matching_apply (ClopenEmb.inl P P) (ClopenEmb.inr P P)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩ (MQ false).disj (Homeomorph.refl _) ⟨p, trivial⟩ ⟨p, trivial, rfl⟩
      exact he1.trans (he2.trans (congrArg embQ.toFun he3)).symm
    | true =>
      rcases h1 with ⟨p, _, rfl⟩
      have he1 := ClopenEmb.matching_apply (embQ0 hd hm aT0 aT1 aU0 aU1 g) (embQ1 hd hm aT0 aT1 aU0 aU1 g)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩ (M BaseIdx.qRot).disj fRot ⟨p, trivial⟩ ⟨p, trivial, rfl⟩
      have he2 := ClopenEmb.matching_apply embQ embQ (MQ true).dom (MQ true).rng
        (Set.disjoint_image_of_injective embQ.inj (MQ true).disj) (MQ true).equiv ⟨Sum.inl p, ⟨p, trivial, rfl⟩⟩ h2
      have he3 := ClopenEmb.matching_apply (ClopenEmb.inl P P) (ClopenEmb.inr P P)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩ (MQ true).disj fRot ⟨p, trivial⟩ ⟨p, trivial, rfl⟩
      exact he1.trans (he2.trans (congrArg embQ.toFun he3)).symm
  exact isForestFamily_embed_lift embQ MQ M (fun b => if b = false then BaseIdx.qId else BaseIdx.qRot)
    (fun a b h => by cases a <;> cases b <;> first | rfl | cases h) hmatchQ
    (isForestFamily_centerQ L_Q haper) w hwne hwred (hstayQ w q hx) q hx hfix


end ConcreteAssembly
end Assembly
end Paper3
