import Paper3.WordsProperInf

/-!
# Paper 3, §8.4: Proposition 7 (`wordSpectrum AF.G = {k | setGcd M ∣ k}`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Words

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly Theorem1

/-! ### 5. Proposition 7 on the Theorem 1 Assembled Forest (§8.4) -/

section Proposition7

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
variable (AF : AssembledForest hd hm aT0 aT1 aU0 aU1 g)

/-- Helper: build a 1-step `TaggedEquiv` from a homeomorphism `f : U ≃ₜ W` along locally constant edge color `col`! -/
private def taggedEquivOfHomeo {V I : Type*} [TopologicalSpace V] [Fintype I]
    (G : ColorGraph V I) {U W : Set V} (hU : IsClopen U) (hW : IsClopen W)
    (f : U ≃ₜ W) (col : U → I) (hcol : IsLocallyConstant col)
    (hedge : ∀ u : U, u.1 ∈ G.active (col u) ∧ G.turn (col u) u.1 = (f u).1) :
    TaggedEquiv G (TaggedClopen.single U hU) (TaggedClopen.single W hW) where
  word := fun p => [col p.2]
  tgtIdx := fun _ => ()
  word_lc := fun _ => hcol.comp fun c => [c]
  tgtIdx_lc := fun _ => .const ()
  valid := fun p => ⟨(hedge p.2).1, trivial⟩
  mem_tgt := fun p => by change G.turn (col p.2) p.2.1 ∈ W; rw [(hedge p.2).2]; exact (f p.2).2
  bij := ⟨fun ⟨⟨⟩, u₁⟩ ⟨⟨⟩, u₂⟩ h => by
    have h1 : G.turn (col u₁) u₁.1 = G.turn (col u₂) u₂.1 := by
      have h2 : ∀ (p q : (TaggedClopen.single W hW).Pt), p = q → p.2.1 = q.2.1 := by rintro _ _ rfl; rfl
      exact h2 _ _ h
    rw [(hedge u₁).2, (hedge u₂).2] at h1
    exact Sigma.ext rfl (heq_of_eq (f.injective (Subtype.ext h1))),
    fun ⟨⟨⟩, w⟩ => ⟨⟨(), f.symm w⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      change G.turn (col (f.symm w)) (f.symm w).1 = w.1
      rw [(hedge (f.symm w)).2]; exact congrArg Subtype.val (f.apply_symm_apply w))))⟩⟩

/-- **§8.4 Key Paradoxical Equivalence**: `Q₀ ≃ (R₀ ⊔ R₁) + Q₀` on `AF.G`! -/
theorem assembled_Q0_paradoxical :
    let Q0 := TaggedClopen.single ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embQ0 ..).rangeClopen.2
    let A := TaggedClopen.single
      (((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 ∪
       ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1)
      ((embR0 ..).rangeClopen.2.union (embR1 ..).rangeClopen.2)
    Nonempty (TaggedEquiv AF.G Q0 (A.add Q0)) := by
  let Q0 := TaggedClopen.single ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embQ0 ..).rangeClopen.2
  let Q1 := TaggedClopen.single ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embQ1 ..).rangeClopen.2
  let R0 := TaggedClopen.single ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embR0 ..).rangeClopen.2
  let R1 := TaggedClopen.single ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embR1 ..).rangeClopen.2
  let J0 := TaggedClopen.single ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embJ0 ..).rangeClopen.2
  let J1 := TaggedClopen.single ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embJ1 ..).rangeClopen.2
  -- 1. `Q₀ ≃ R₁ + J₁` via `beta`!
  have hdjR1J1 : Disjoint ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1
      ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  let eBeta : TaggedEquiv AF.G Q0 (R1.add J1) :=
    (taggedEquivOfHomeo AF.G _ _ AF.betaHomeo (fun _ => cThree d hd) (.const _) fun u => by
      rcases u.2 with ⟨q, hq⟩
      have h1 := AF.beta_edge q
      have hsub : (⟨(embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun q, ⟨q, rfl⟩⟩ :
          ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1) = u := Subtype.ext hq
      rw [← hq]; simpa [hsub] using h1).trans
    (TaggedEquiv.unionDisj AF.G (embR1 ..).rangeClopen.2 (embJ1 ..).rangeClopen.2 hdjR1J1).symm
  -- 2. `R₀ + J₀ ≃ J₁` via `alpha` (gluing the `(c, z)` cells)!
  have hdjR0J0 : Disjoint ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1
      ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  let eAlpha : TaggedEquiv AF.G (R0.add J0) J1 := by
    let αCol (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) : Fin (d + 1) :=
      match x with
      | Sum.inr (Sum.inl (Sum.inl (Sum.inr tR0))) =>
          palettePerm hd (theta1Color hd hm aT0 aT1 aU0 aU1 g tR0) ⟨0, by omega⟩
      | Sum.inr (Sum.inl (Sum.inr (Sum.inl tJ0))) =>
          theta0Color hd hm aT0 aT1 aU0 aU1 g tJ0
      | _ => ⟨0, by omega⟩
    refine
      { word := fun p => [αCol p.2.1]
        tgtIdx := fun _ => ()
        word_lc := fun i => by
          cases i with
          | inl u =>
            cases u
            let eR0 := embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
            have hcol_lc : IsLocallyConstant (fun x : (eR0.rangeClopen).1 =>
                [palettePerm hd (theta1Color hd hm aT0 aT1 aU0 aU1 g (eR0.homeoRange.symm x)) ⟨0, by omega⟩]) :=
              (((IsLocallyConstant.iff_continuous _).mpr (continuous_theta1Color hd hm aT0 aT1 aU0 aU1 g)).comp_continuous
                eR0.homeoRange.symm.continuous).comp fun c => [palettePerm hd c ⟨0, by omega⟩]
            have hEq : (fun x : (eR0.rangeClopen).1 => [αCol x.1]) =
                fun x : (eR0.rangeClopen).1 =>
                  [palettePerm hd (theta1Color hd hm aT0 aT1 aU0 aU1 g (eR0.homeoRange.symm x)) ⟨0, by omega⟩] := by
              funext x
              have hx : x.1 = eR0.toFun (eR0.homeoRange.symm x) :=
                congrArg Subtype.val (eR0.homeoRange.apply_symm_apply x).symm
              rw [hx]; rfl
            change IsLocallyConstant (fun x : (eR0.rangeClopen).1 => [αCol x.1])
            rw [hEq]; exact hcol_lc
          | inr u =>
            cases u
            let eJ0 := embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
            have hcol_lc : IsLocallyConstant (fun x : (eJ0.rangeClopen).1 =>
                [theta0Color hd hm aT0 aT1 aU0 aU1 g (eJ0.homeoRange.symm x)]) :=
              (((IsLocallyConstant.iff_continuous _).mpr (continuous_theta0Color hd hm aT0 aT1 aU0 aU1 g)).comp_continuous
                eJ0.homeoRange.symm.continuous).comp fun c => [c]
            have hEq : (fun x : (eJ0.rangeClopen).1 => [αCol x.1]) =
                fun x : (eJ0.rangeClopen).1 =>
                  [theta0Color hd hm aT0 aT1 aU0 aU1 g (eJ0.homeoRange.symm x)] := by
              funext x
              have hx : x.1 = eJ0.toFun (eJ0.homeoRange.symm x) :=
                congrArg Subtype.val (eJ0.homeoRange.apply_symm_apply x).symm
              rw [hx]; rfl
            change IsLocallyConstant (fun x : (eJ0.rangeClopen).1 => [αCol x.1])
            rw [hEq]; exact hcol_lc
        tgtIdx_lc := fun _ => .const ()
        valid := fun p => by
          rcases p with ⟨⟨⟩ | ⟨⟩, x⟩
          · rcases x.2 with ⟨t, ht⟩
            let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
            have h1 := AF.alphaR0_edge c₀ x.1 (ht ▸ ⟨t, rfl, rfl⟩)
            have hcEq : αCol x.1 = palettePerm hd c₀.1 ⟨0, by omega⟩ := by rw [← ht]; rfl
            exact ⟨by rw [hcEq]; exact h1.1, trivial⟩
          · rcases x.2 with ⟨t, ht⟩
            let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
            let z₀ : GBox g := theta0Deficit hd hm aT0 aT1 aU0 aU1 g t
            have h1 := AF.alphaJ0_edge c₀ z₀ x.1 (ht ▸ ⟨t, ⟨rfl, rfl⟩, rfl⟩)
            have hcEq : αCol x.1 = c₀.1 := by rw [← ht]; rfl
            exact ⟨by rw [hcEq]; exact h1.1, trivial⟩
        mem_tgt := fun p => by
          rcases p with ⟨⟨⟩ | ⟨⟩, x⟩
          · rcases x.2 with ⟨t, ht⟩
            let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
            have h1 := AF.alphaR0_edge c₀ x.1 (ht ▸ ⟨t, rfl, rfl⟩)
            change AF.G.turn (αCol x.1) x.1 ∈ _
            have hcEq : αCol x.1 = palettePerm hd c₀.1 ⟨0, by omega⟩ := by rw [← ht]; rfl
            rw [hcEq, h1.2]
            rcases (AF.alphaHomeo c₀ (visBoxZero g) _).2 with ⟨t', _, hEq⟩; exact ⟨t', hEq⟩
          · rcases x.2 with ⟨t, ht⟩
            let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
            let z₀ : GBox g := theta0Deficit hd hm aT0 aT1 aU0 aU1 g t
            have h1 := AF.alphaJ0_edge c₀ z₀ x.1 (ht ▸ ⟨t, ⟨rfl, rfl⟩, rfl⟩)
            change AF.G.turn (αCol x.1) x.1 ∈ _
            have hcEq : αCol x.1 = c₀.1 := by rw [← ht]; rfl
            rw [hcEq, h1.2]
            rcases (AF.alphaHomeo c₀ z₀ _).2 with ⟨t', _, hEq⟩; exact ⟨t', hEq⟩
        bij := by
          -- Every cell `(c, z)` is mapped bijectively by `AF.alphaHomeo c z` onto `J₁(c, z)`, which partition `J₁`!
          refine ⟨?_, ?_⟩
          · intro p₁ p₂ h
            have hEnd : AF.G.turn (αCol p₁.2.1) p₁.2.1 = AF.G.turn (αCol p₂.2.1) p₂.2.1 := by
              have h2 : ∀ (a b : J1.Pt), a = b → a.2.1 = b.2.1 := by rintro _ _ rfl; rfl
              exact h2 _ _ h
            -- Compute `(c, z)` of the target `y ∈ J₁`!
            have hcell : ∀ (p : (R0.add J0).Pt),
                ∃ (c : ColClass d hd) (z : GBox g)
                  (hp : p.2.1 ∈ (if z = visBoxZero g then
                    ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 ∪
                    ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1
                  else ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1)),
                  AF.G.turn (αCol p.2.1) p.2.1 = (AF.alphaHomeo c z ⟨p.2.1, hp⟩).1 := by
              rintro ⟨⟨⟩ | ⟨⟩, x⟩
              · rcases x.2 with ⟨t, ht⟩
                let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
                have hxR : x.1 ∈ ((embR0 ..).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c₀)).1 := ht ▸ ⟨t, rfl, rfl⟩
                refine ⟨c₀, visBoxZero g, by simp [hxR], ?_⟩
                have hcEq : αCol x.1 = palettePerm hd c₀.1 ⟨0, by omega⟩ := by rw [← ht]; rfl
                rw [hcEq]; exact (AF.alphaR0_edge c₀ x.1 hxR).2
              · rcases x.2 with ⟨t, ht⟩
                let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
                let z₀ : GBox g := theta0Deficit hd hm aT0 aT1 aU0 aU1 g t
                have hxJ : x.1 ∈ ((embJ0 ..).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c₀ z₀)).1 := ht ▸ ⟨t, ⟨rfl, rfl⟩, rfl⟩
                refine ⟨c₀, z₀, by split_ifs; exact Or.inr hxJ; exact hxJ, ?_⟩
                have hcEq : αCol x.1 = c₀.1 := by rw [← ht]; rfl
                rw [hcEq]; exact (AF.alphaJ0_edge c₀ z₀ x.1 hxJ).2
            obtain ⟨c₁, z₁, hp₁, he₁⟩ := hcell p₁
            obtain ⟨c₂, z₂, hp₂, he₂⟩ := hcell p₂
            rw [he₁, he₂] at hEnd
            rcases (AF.alphaHomeo c₁ z₁ ⟨p₁.2.1, hp₁⟩).2 with ⟨t₁, ht₁, hEq₁⟩
            rcases (AF.alphaHomeo c₂ z₂ ⟨p₂.2.1, hp₂⟩).2 with ⟨t₂, ht₂, hEq₂⟩
            have htt : t₁ = t₂ := (embJ1 ..).inj (hEq₁.trans (hEnd.trans hEq₂.symm))
            subst htt
            have hc12 : c₁ = c₂ := Subtype.ext (ht₁.1.symm.trans ht₂.1)
            have hz12 : z₁ = z₂ := ht₁.2.symm.trans ht₂.2
            subst hc12; subst hz12
            have hxEq : p₁.2.1 = p₂.2.1 :=
              congrArg Subtype.val ((AF.alphaHomeo c₁ z₁).injective (Subtype.ext hEnd))
            rcases p₁ with ⟨⟨⟩ | ⟨⟩, x₁⟩ <;> rcases p₂ with ⟨⟨⟩ | ⟨⟩, x₂⟩
            · exact pt_ext rfl hxEq
            · exact (Set.disjoint_left.mp hdjR0J0 x₁.2 (hxEq ▸ x₂.2)).elim
            · exact (Set.disjoint_left.mp hdjR0J0 x₂.2 (hxEq.symm ▸ x₁.2)).elim
            · exact pt_ext rfl hxEq
          · rintro ⟨⟨⟩, ⟨y, ⟨t, rfl⟩⟩⟩
            let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
            generalize hzDef : theta1Deficit hd hm aT0 aT1 aU0 aU1 g t = z₀
            let pre := (AF.alphaHomeo c₀ z₀).symm ⟨(embJ1 ..).toFun t, ⟨t, ⟨rfl, hzDef⟩, rfl⟩⟩
            have hpre := pre.2
            have happly : (AF.alphaHomeo c₀ z₀ pre).1 = (embJ1 ..).toFun t :=
              congrArg Subtype.val ((AF.alphaHomeo c₀ z₀).apply_symm_apply _)
            by_cases hz : z₀ = visBoxZero g
            · subst hz
              simp only [↓reduceIte] at hpre
              rcases hpre with hR0 | hJ0
              · rcases hR0 with ⟨t', ht', hEq'⟩
                have h1 := AF.alphaR0_edge c₀ pre.1 ⟨t', ht', hEq'⟩
                refine ⟨⟨Sum.inl (), ⟨pre.1, ⟨t', hEq'⟩⟩⟩, pt_ext rfl ?_⟩
                change AF.G.turn (αCol pre.1) pre.1 = (embJ1 ..).toFun t
                have hcEq : αCol pre.1 = palettePerm hd c₀.1 ⟨0, by omega⟩ := by
                  rw [← hEq']; change palettePerm hd (theta1Color hd hm aT0 aT1 aU0 aU1 g t') _ = _; rw [ht']
                rw [hcEq, h1.2]; exact happly
              · rcases hJ0 with ⟨t', ht', hEq'⟩
                have h1 := AF.alphaJ0_edge c₀ (visBoxZero g) pre.1 ⟨t', ht', hEq'⟩
                refine ⟨⟨Sum.inr (), ⟨pre.1, ⟨t', hEq'⟩⟩⟩, pt_ext rfl ?_⟩
                change AF.G.turn (αCol pre.1) pre.1 = (embJ1 ..).toFun t
                have hcEq : αCol pre.1 = c₀.1 := by rw [← hEq']; exact ht'.1
                rw [hcEq, h1.2]; exact happly
            · simp only [hz, ↓reduceIte] at hpre
              rcases hpre with ⟨t', ht', hEq'⟩
              have h1 := AF.alphaJ0_edge c₀ z₀ pre.1 ⟨t', ht', hEq'⟩
              refine ⟨⟨Sum.inr (), ⟨pre.1, ⟨t', hEq'⟩⟩⟩, pt_ext rfl ?_⟩
              change AF.G.turn (αCol pre.1) pre.1 = (embJ1 ..).toFun t
              have hcEq : αCol pre.1 = c₀.1 := by rw [← hEq']; exact ht'.1
              rw [hcEq, h1.2]; exact happly }
  -- 3. `J₀ ≃ Q₁ ≃ Q₀` via `gamma` and `qId`!
  let eGamma : TaggedEquiv AF.G J0 Q1 :=
    taggedEquivOfHomeo AF.G _ _ AF.gammaHomeo (fun _ => cThree d hd) (.const _) fun u => by
      rcases u.2 with ⟨t, ht⟩
      have h1 := AF.gamma_edge t
      have hsub : (⟨(embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun t, ⟨t, rfl⟩⟩ :
          ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1) = u := Subtype.ext ht
      rw [← ht]; simpa [hsub] using h1
  let eQId : TaggedEquiv AF.G Q0 Q1 :=
    taggedEquivOfHomeo AF.G _ _
      ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.symm.trans
        (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange)
      (fun _ => ⟨0, by omega⟩) (.const _) fun u => by
      let e0 := embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
      let q := e0.homeoRange.symm u
      have hu : u.1 = e0.toFun q := congrArg Subtype.val (e0.homeoRange.apply_symm_apply u).symm
      rw [hu]; exact AF.qId_edge q
  let eJ0Q0 : TaggedEquiv AF.G J0 Q0 := eGamma.trans eQId.symm
  -- Combine: `Q₀ ≃ R₁ + J₁ ≃ R₁ + (R₀ + J₀) ≃ (R₀ + R₁) + Q₀ ≃ A + Q₀`!
  have hdjR0R1 : Disjoint ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1
      ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  exact ⟨eBeta.trans
    (((TaggedEquiv.refl AF.G R1).sumCongr (eAlpha.symm.trans ((TaggedEquiv.refl AF.G R0).sumCongr eJ0Q0))).trans
      ((TaggedEquiv.addAssoc AF.G R1 R0 Q0).symm.trans
        (((TaggedEquiv.addComm AF.G R1 R0).trans
          (TaggedEquiv.unionDisj AF.G (embR0 ..).rangeClopen.2 (embR1 ..).rangeClopen.2 hdjR0R1)).sumCongr
          (TaggedEquiv.refl AF.G Q0))))⟩

/-- Proper infiniteness of both sides `V₀` and `V₁` on `AF.G` (§8.4): `2 V_s ⪯ V_s`! -/
theorem assembled_side_properInf (s : Bool) :
    let Vs := TaggedClopen.single (AF.G.sideSet s) (AF.G.isClopen_sideSet s)
    TaggedEmbed AF.G (Vs.add Vs) Vs := by
  have : CompactSpace _ := AF.hCantor.compact
  let ASet : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :=
    ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 ∪
    ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1
  have hAcl : IsClopen ASet := (embR0 ..).rangeClopen.2.union (embR1 ..).rangeClopen.2
  have hAne : ASet.Nonempty :=
    let ⟨t, _⟩ := cell1_nonempty hd hm aT0 aT1 aU0 aU1 g ⟨cStar d, cStar_ne_cThree hd⟩ (visBoxZero g)
    ⟨_, Or.inl ⟨t, rfl⟩⟩
  let A := TaggedClopen.single ASet hAcl
  let Q0 := TaggedClopen.single ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embQ0 ..).rangeClopen.2
  let Q1 := TaggedClopen.single ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 (embQ1 ..).rangeClopen.2
  -- From `Q₀ ≃ A + Q₀`, iterate to get `copies n A ⪯ Q₀` for EVERY `n : ℕ`!
  obtain ⟨ePar⟩ := assembled_Q0_paradoxical hd hm AF
  have hIter : ∀ n : ℕ, TaggedEmbed AF.G (TaggedClopen.copies n ASet hAcl) Q0 := by
    intro n; induction n with
    | zero =>
      exact ⟨Q0, ⟨TaggedEquiv.reindex AF.G (Equiv.emptySum (Fin 0) Unit)
        (fun x => by cases x with | inl h => exact Fin.elim0 h | inr u => cases u; rfl)⟩⟩
    | succ n ih =>
      obtain ⟨D, ⟨eD⟩⟩ := ih
      let fin1Unit : Fin 1 ≃ Unit :=
        { toFun := fun _ => (), invFun := fun _ => ⟨0, by omega⟩,
          left_inv := fun i => Fin.ext (by omega), right_inv := fun u => by cases u; rfl }
      have hsplit : TaggedEquiv AF.G (TaggedClopen.copies (n + 1) ASet hAcl)
          (A.add (TaggedClopen.copies n ASet hAcl)) :=
        (TaggedEquiv.copiesAdd AF.G n 1 ASet hAcl).symm.trans
          ((TaggedEquiv.addComm AF.G _ _).trans
            ((TaggedEquiv.reindex AF.G fin1Unit (fun _ => rfl)).sumCongr (TaggedEquiv.refl AF.G _)))
      exact ⟨D, ⟨((hsplit.sumCongr (TaggedEquiv.refl AF.G D)).trans
        ((TaggedEquiv.addAssoc AF.G A _ D).trans
          (((TaggedEquiv.refl AF.G A).sumCongr eD).trans ePar.symm)))⟩⟩
  -- Minimality + compactness embeds `V` into `copies a A` for some `a`!
  obtain ⟨a, hV_emb⟩ := taggedEmbed_univ_copies_of_minimal AF.G AF.hMinimal hAcl hAne
  -- Embed `Vs` into `V`, hence `Vs + Vs ⪯ copies a A + copies a A ≃ copies (2a) A ⪯ Q₀ ≃ Q₁`!
  let Vs := TaggedClopen.single (AF.G.sideSet s) (AF.G.isClopen_sideSet s)
  have hVs_A : TaggedEmbed AF.G Vs (TaggedClopen.copies a ASet hAcl) :=
    taggedEmbed_trans (taggedEmbed_subset_univ AF.G (AF.G.isClopen_sideSet s)) hV_emb
  have h2Vs_Q0 : TaggedEmbed AF.G (Vs.add Vs) Q0 :=
    taggedEmbed_trans (taggedEmbed_sumCongr hVs_A hVs_A)
      (taggedEmbed_trans (taggedEmbed_of_equiv (TaggedEquiv.copiesAdd AF.G a a ASet hAcl)) (hIter (a + a)))
  -- Finally embed `Q₀ ⪯ V₀` (when `s = false`) and `Q₀ ≃ Q₁ ⪯ V₁` (when `s = true`)!
  cases s with
  | false =>
    have hsub : ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 ⊆ AF.G.sideSet false := by
      rintro _ ⟨_, rfl⟩; change AF.G.side _ = false; rw [congrFun AF.hSide]; rfl
    have hQ0_V0 : TaggedEmbed AF.G Q0 Vs :=
      ⟨TaggedClopen.single (AF.G.sideSet false \ ((embQ0 ..).rangeClopen).1)
        ((AF.G.isClopen_sideSet false).diff (embQ0 ..).rangeClopen.2),
        ⟨(TaggedEquiv.unionDisj AF.G (embQ0 ..).rangeClopen.2 _ disjoint_sdiff_self_right).trans
          (TaggedEquiv.reindex AF.G (Equiv.refl Unit) (fun _ => Set.union_sdiff_cancel hsub))⟩⟩
    exact taggedEmbed_trans h2Vs_Q0 hQ0_V0
  | true =>
    let eQId : TaggedEquiv AF.G Q0 Q1 :=
      taggedEquivOfHomeo AF.G _ _
        ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.symm.trans
          (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange)
        (fun _ => ⟨0, by omega⟩) (.const _) fun u => by
        let e0 := embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
        let q := e0.homeoRange.symm u
        have hu : u.1 = e0.toFun q := congrArg Subtype.val (e0.homeoRange.apply_symm_apply u).symm
        rw [hu]; exact AF.qId_edge q
    have hsub : ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 ⊆ AF.G.sideSet true := by
      rintro _ ⟨_, rfl⟩; change AF.G.side _ = true; rw [congrFun AF.hSide]; rfl
    have hQ1_V1 : TaggedEmbed AF.G Q1 Vs :=
      ⟨TaggedClopen.single (AF.G.sideSet true \ ((embQ1 ..).rangeClopen).1)
        ((AF.G.isClopen_sideSet true).diff (embQ1 ..).rangeClopen.2),
        ⟨(TaggedEquiv.unionDisj AF.G (embQ1 ..).rangeClopen.2 _ disjoint_sdiff_self_right).trans
          (TaggedEquiv.reindex AF.G (Equiv.refl Unit) (fun _ => Set.union_sdiff_cancel hsub))⟩⟩
    exact taggedEmbed_trans h2Vs_Q0 (taggedEmbed_trans (taggedEmbed_of_equiv eQId) hQ1_V1)

/-- **Proposition 7 (Paper 3, §8.4)**: On the forest constructed in Theorem 1 (for any `d ≥ 3`
and admissible `(M, U₀, U₁, T₀, T₁)`), the word spectrum `W(G)` is `gcd(M)ℕ₀`! -/
theorem proposition7 {M : AddSubmonoid ℕ} (hdM : d ∈ M)
    (AFg : AssembledForest hd hm aT0 aT1 aU0 aU1 (genVec d M)) :
    wordSpectrum AFg.G = {k : ℕ | setGcd (M : Set ℕ) ∣ k} := by
  have : CompactSpace _ := AFg.hCantor.compact
  have hC : AFg.G.clopenPerfect = (M : Set ℕ) := clopenPerfect_eq hd hm hdM AFg
  ext k
  constructor
  · intro hk
    have hdvd := wordSpectrum_subset_gcd AFg.G AFg.hRegular (by omega) k hk
    rwa [hC] at hdvd
  · intro hdvd
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨{
        word := fun p => Fin.elim0 p.2
        copy := fun p => Fin.elim0 p.2
        word_lc := by rw [IsLocallyConstant.iff_eventually_eq]; intro p; exact Fin.elim0 p.2
        copy_lc := by rw [IsLocallyConstant.iff_eventually_eq]; intro p; exact Fin.elim0 p.2
        valid := fun p => Fin.elim0 p.2
        side_end := fun p => Fin.elim0 p.2
        bij := ⟨fun p => Fin.elim0 p.2, fun q => Fin.elim0 q.2⟩ }⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨r, hrM, hrkM⟩ := exists_shift_mem_of_setGcd_dvd ⟨d, hdM, by omega⟩ hdvd
      have hrC : r ∈ AFg.G.clopenPerfect := hC.symm ▸ hrM
      have hrkC : r + k ∈ AFg.G.clopenPerfect := hC.symm ▸ hrkM
      obtain ⟨inst_r, hp_r, hlc_r⟩ := hrC
      obtain ⟨inst_rk, hp_rk, hlc_rk⟩ := hrkC
      let V0s := TaggedClopen.single (AFg.G.sideSet false) (AFg.G.isClopen_sideSet false)
      let V1s := TaggedClopen.single (AFg.G.sideSet true) (AFg.G.isClopen_sideSet true)
      let A := TaggedClopen.copies k (AFg.G.sideSet false) (AFg.G.isClopen_sideSet false)
      let B := TaggedClopen.copies k (AFg.G.sideSet true) (AFg.G.isClopen_sideSet true)
      let T0 := TaggedClopen.copies r (AFg.G.sideSet false) (AFg.G.isClopen_sideSet false)
      let T1 := TaggedClopen.copies r (AFg.G.sideSet true) (AFg.G.isClopen_sideSet true)
      let eT : TaggedEquiv AFg.G T0 T1 := taggedEquivOfClopenPerfect hp_r hlc_r
      let eRK : TaggedEquiv AFg.G (TaggedClopen.copies (r + k) _ (AFg.G.isClopen_sideSet false))
          (TaggedClopen.copies (r + k) _ (AFg.G.isClopen_sideSet true)) :=
        taggedEquivOfClopenPerfect hp_rk hlc_rk
      -- `A + T₀ ≃ B + T₀` via `(r + k) V₀ ≃ (r + k) V₁` and `T₁ ≃ T₀`!
      let eAB : TaggedEquiv AFg.G (A.add T0) (B.add T0) :=
        ((TaggedEquiv.addComm AFg.G A T0).trans
          ((TaggedEquiv.copiesAdd AFg.G r k _ _).trans
            (eRK.trans ((TaggedEquiv.copiesAdd AFg.G r k _ _).symm.trans
              ((TaggedEquiv.addComm AFg.G T1 B).trans
                ((TaggedEquiv.refl AFg.G B).sumCongr eT.symm))))))
      -- Proper infiniteness gives `A + T₀ ⪯ A` and `B + T₀ ⪯ B` (using `k ≥ 1`)!
      have hEmbed_side : ∀ (s : Bool),
          TaggedEmbed AFg.G
            ((TaggedClopen.copies k (AFg.G.sideSet s) (AFg.G.isClopen_sideSet s)).add
              (TaggedClopen.copies r (AFg.G.sideSet s) (AFg.G.isClopen_sideSet s)))
            (TaggedClopen.copies k (AFg.G.sideSet s) (AFg.G.isClopen_sideSet s)) := fun s => by
        let Vs := TaggedClopen.single (AFg.G.sideSet s) (AFg.G.isClopen_sideSet s)
        have hpi := assembled_side_properInf hd hm AFg s
        have hkr : TaggedEmbed AFg.G (TaggedClopen.copies (k + r) _ (AFg.G.isClopen_sideSet s)) Vs :=
          taggedEmbed_copies_of_properInf (AFg.G.isClopen_sideSet s) hpi (k + r)
        -- Embed `Vs` into `copies k Vs` (since `k ≥ 1`, pick copy `0`, complement `copies (k - 1) Vs`)!
        have hV_k : TaggedEmbed AFg.G Vs (TaggedClopen.copies k (AFg.G.sideSet s) (AFg.G.isClopen_sideSet s)) := by
          have hk1 : 1 + (k - 1) = k := by omega
          let U := AFg.G.sideSet s
          let hU := AFg.G.isClopen_sideSet s
          let unitFin1 : Vs.Idx ≃ (TaggedClopen.copies 1 U hU).Idx :=
            { toFun := fun _ => ⟨0, by omega⟩, invFun := fun _ => (),
              left_inv := fun u => by cases u; rfl, right_inv := fun i => Fin.ext (by omega) }
          let e1k : (TaggedClopen.copies (1 + (k - 1)) U hU).Idx ≃ (TaggedClopen.copies k U hU).Idx :=
            finCongr hk1
          exact ⟨TaggedClopen.copies (k - 1) U hU,
            ⟨((TaggedEquiv.reindex AFg.G unitFin1 (fun _ => rfl)).sumCongr
              (TaggedEquiv.refl AFg.G (TaggedClopen.copies (k - 1) U hU))).trans
              ((TaggedEquiv.copiesAdd AFg.G 1 (k - 1) U hU).trans
                (TaggedEquiv.reindex AFg.G e1k (fun _ => rfl)))⟩⟩
        exact taggedEmbed_trans (taggedEmbed_of_equiv (TaggedEquiv.copiesAdd AFg.G k r _ _))
          (taggedEmbed_trans hkr hV_k)
      have hA_emb : TaggedEmbed AFg.G (A.add T0) A := hEmbed_side false
      have hB_emb : TaggedEmbed AFg.G (B.add T0) B :=
        taggedEmbed_trans (taggedEmbed_of_equiv ((TaggedEquiv.refl AFg.G B).sumCongr eT)) (hEmbed_side true)
      obtain ⟨eFinal⟩ := taggedEquiv_cancel AFg.G eAB hA_emb hB_emb
      exact ⟨clopenWordBijectionOfTaggedEquiv eFinal⟩

end Proposition7

end Words
end Paper3
