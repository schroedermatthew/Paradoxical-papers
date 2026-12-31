import Paper3.AssemblyPiecesDef

/-!
# Paper 3, §7.2: Range disjointness and `assembledG := colorGraphOfPieces`
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

section ConcreteAssemblyProof

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

theorem assembledPieces_disj_rng (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ∀ p₁ p₂ : PieceIdx d hd g, p₁ ≠ p₂ →
      (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₁).col = (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₂).col →
      Disjoint (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₁).rng.1
        (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₂).rng.1 := by
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  let MAll := B.MAll
  have hMAll1 := B.hMAll1
  have hrng_term0 := assembledPieces_rng_term0 hd hm aT0 aT1 aU0 aU1 g B
  have hrng_term1 := assembledPieces_rng_term1 hd hm aT0 aT1 aU0 aU1 g B
  intro p₁ p₂ hne hcol
  change (pieces p₁).col = (pieces p₂).col at hcol
  change Disjoint (pieces p₁).rng.1 (pieces p₂).rng.1
  rw [Set.disjoint_left]; intro y h1 h2
  ·
    rcases y with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
    · -- `T₀` (side 1): ONLY `oldT0`!
      have hmem : ∀ p : PieceIdx d hd g, (embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xT0 ∈ (pieces p).rng.1 →
          ∃ c, p = PieceIdx.oldT0 c := fun p hp => by
        have hsub := (pieces p).rng_sub hp
        cases p <;> simp only [pieces, assembledPieces] at hsub
        · exact ⟨_, rfl⟩
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, h⟩; cases h
        · rcases hsub with (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
        · rcases hsub with ⟨_, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
      obtain ⟨c₁, rfl⟩ := hmem p₁ h1; obtain ⟨c₂, rfl⟩ := hmem p₂ h2
      exact hne (congrArg PieceIdx.oldT0 hcol)
    · -- `T₁` (side 1): only `oldT1` and `term1`!
      have hmemT1 : ∀ p : PieceIdx d hd g, (embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xT1 ∈ (pieces p).rng.1 →
          (∃ c, p = PieceIdx.oldT1 c ∧ xT1 ∈ (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.active c) ∨
          (∃ c hx, p = PieceIdx.term1 c ∧ theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT1, hx⟩) = c.1) := fun p hp => by
        cases p with
        | oldT1 c =>
          have hsub := (pieces (PieceIdx.oldT1 c)).rng_sub hp
          rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact ⟨c, rfl, (embT1 ..).inj hEq ▸ ha⟩
        | term1 c =>
          rw [hrng_term1 c] at hp
          rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · have hax : a = xT1 := (embT1 ..).inj hEq; subst hax; right; exact ⟨c, ha, rfl, hc⟩
          · cases hEq
        | _ =>
          have hsub := (pieces _).rng_sub hp
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
      rcases hmemT1 p₁ h1 with ⟨c₁, rfl, ha₁⟩ | ⟨c₁, hx₁, rfl, hc₁⟩ <;>
      rcases hmemT1 p₂ h2 with ⟨c₂, rfl, ha₂⟩ | ⟨c₂, hx₂, rfl, hc₂⟩
      · exact hne (congrArg PieceIdx.oldT1 hcol)
      · have hnot := (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT1, hx₂⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₂, ← hcol] at hnot; exact hnot ha₁
      · have hnot := (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT1, hx₁⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₁, hcol] at hnot; exact hnot ha₂
      · exact hne (congrArg PieceIdx.term1 (Subtype.ext hcol))
    · -- `U₀` (side 1): ONLY `oldU0`!
      have hmem : ∀ p : PieceIdx d hd g, (embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xU0 ∈ (pieces p).rng.1 →
          ∃ c, p = PieceIdx.oldU0 c := fun p hp => by
        have hsub := (pieces p).rng_sub hp
        cases p <;> simp only [pieces, assembledPieces] at hsub
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · exact ⟨_, rfl⟩
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, h⟩; cases h
        · rcases hsub with (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
        · rcases hsub with ⟨_, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
        · rcases hsub with ⟨_, _, h⟩; cases h
      obtain ⟨c₁, rfl⟩ := hmem p₁ h1; obtain ⟨c₂, rfl⟩ := hmem p₂ h2
      exact hne (congrArg PieceIdx.oldU0 hcol)
    · -- `U₁` (side 1): only `oldU1` and `term1`!
      have hmemU1 : ∀ p : PieceIdx d hd g, (embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xU1 ∈ (pieces p).rng.1 →
          (∃ c, p = PieceIdx.oldU1 c ∧ xU1 ∈ (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.active c) ∨
          (∃ c hx, p = PieceIdx.term1 c ∧ theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU1, hx⟩) = c.1) := fun p hp => by
        cases p with
        | oldU1 c =>
          have hsub := (pieces (PieceIdx.oldU1 c)).rng_sub hp
          rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact ⟨c, rfl, (embU1 ..).inj hEq ▸ ha⟩
        | term1 c =>
          rw [hrng_term1 c] at hp
          rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · cases hEq
          · have hax : a = xU1 := (embU1 ..).inj hEq; subst hax; right; exact ⟨c, ha, rfl, hc⟩
        | _ =>
          have hsub := (pieces _).rng_sub hp
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
      rcases hmemU1 p₁ h1 with ⟨c₁, rfl, ha₁⟩ | ⟨c₁, hx₁, rfl, hc₁⟩ <;>
      rcases hmemU1 p₂ h2 with ⟨c₂, rfl, ha₂⟩ | ⟨c₂, hx₂, rfl, hc₂⟩
      · exact hne (congrArg PieceIdx.oldU1 hcol)
      · have hnot := (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU1, hx₂⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₂, ← hcol] at hnot; exact hnot ha₁
      · have hnot := (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU1, hx₁⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₁, hcol] at hnot; exact hnot ha₂
      · exact hne (congrArg PieceIdx.term1 (Subtype.ext hcol))
    · -- `R₁` (side 1): only `term0 c₀`, `rj0 k c₀ z₀`, `beta`!
      let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tR1, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tR1).1⟩
      let z₀ : GBox g := theta0Deficit hd hm aT0 aT1 aU0 aU1 g tR1
      have hmemR1 : ∀ p : PieceIdx d hd g, (embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun tR1 ∈ (pieces p).rng.1 →
          p = PieceIdx.term0 c₀ ∨ (∃ k, p = PieceIdx.rj0 k c₀ z₀) ∨ p = PieceIdx.beta := fun p hp => by
        cases p with
        | term0 c =>
          rw [hrng_term0 c] at hp
          rcases hp with ⟨t', ht', hEq⟩; have := (embR1 ..).inj hEq; subst this
          exact Or.inl (congrArg PieceIdx.term0 (Subtype.ext ht'.symm))
        | rj0 k c z =>
          have hsub := (pieces (PieceIdx.rj0 k c z)).rng_sub hp
          rcases hsub with ⟨t', ht', hEq⟩; have := (embR1 ..).inj hEq; subst this
          exact Or.inr (Or.inl ⟨k, by rw [show c = c₀ from Subtype.ext ht'.1.symm, show z = z₀ from ht'.2.symm]⟩)
        | beta => exact Or.inr (Or.inr rfl)
        | _ =>
          have hsub := (pieces _).rng_sub hp
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
      rcases hmemR1 p₁ h1 with rfl | ⟨k₁, rfl⟩ | rfl <;>
      rcases hmemR1 p₂ h2 with rfl | ⟨k₂, rfl⟩ | rfl
      · exact hne rfl
      · exact hpp_ne_one c₀ k₂ hcol.symm
      · exact c₀.2 hcol
      · exact hpp_ne_one c₀ k₁ hcol
      · have hk : k₁ = k₂ := Fin.ext (by
          have := Fin.ext_iff.mp ((palettePerm hd c₀.1).injective hcol); dsimp only at this; omega)
        exact hne (by rw [hk])
      · exact hpp_ne_three c₀ k₁ hcol
      · exact c₀.2 hcol.symm
      · exact hpp_ne_three c₀ k₂ hcol.symm
      · exact hne rfl
    · -- `R₀` (side 0): NO piece has `rng` in `R₀`!
      have h1' := hMAll1 (pieces p₁).idx ((pieces p₁).rng_sub h1); cases h1'
    · -- `J₀` (side 0): NO piece has `rng` in `J₀`!
      have h1' := hMAll1 (pieces p₁).idx ((pieces p₁).rng_sub h1); cases h1'
    · -- `J₁` (side 1): only `rj1 k c₀ z₀`, `beta`, `alphaJ0 c₀ z₀`, and (if `z₀ = 0`) `alphaR0 c₀`!
      let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tJ1, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tJ1).1⟩
      let z₀ : GBox g := theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1
      have hmemJ1 : ∀ p : PieceIdx d hd g, (embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun tJ1 ∈ (pieces p).rng.1 →
          (∃ k, p = PieceIdx.rj1 k c₀ z₀) ∨ p = PieceIdx.beta ∨ p = PieceIdx.alphaJ0 c₀ z₀ ∨ p = PieceIdx.alphaR0 c₀ := fun p hp => by
        cases p with
        | rj1 k c z =>
          have hsub := (pieces (PieceIdx.rj1 k c z)).rng_sub hp
          rcases hsub with ⟨t', ht', hEq⟩; have := (embJ1 ..).inj hEq; subst this
          exact Or.inl ⟨k, by rw [show c = c₀ from Subtype.ext ht'.1.symm, show z = z₀ from ht'.2.symm]⟩
        | beta => exact Or.inr (Or.inl rfl)
        | alphaJ0 c z =>
          have hsub := (pieces (PieceIdx.alphaJ0 c z)).rng_sub hp
          rcases hsub with ⟨t', ht', hEq⟩; have := (embJ1 ..).inj hEq; subst this
          exact Or.inr (Or.inr (Or.inl (by rw [show c = c₀ from Subtype.ext ht'.1.symm, show z = z₀ from ht'.2.symm])))
        | alphaR0 c =>
          have hsub := (pieces (PieceIdx.alphaR0 c)).rng_sub hp
          rcases hsub with ⟨t', ht', hEq⟩; have := (embJ1 ..).inj hEq; subst this
          exact Or.inr (Or.inr (Or.inr (congrArg PieceIdx.alphaR0 (Subtype.ext ht'.1.symm))))
        | _ =>
          have hsub := (pieces _).rng_sub hp
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
      rcases hmemJ1 p₁ h1 with ⟨k₁, rfl⟩ | rfl | rfl | rfl <;>
      rcases hmemJ1 p₂ h2 with ⟨k₂, rfl⟩ | rfl | rfl | rfl
      · have hk : k₁ = k₂ := Fin.ext (by
          have := Fin.ext_iff.mp ((palettePerm hd c₀.1).injective hcol); dsimp only at this; omega)
        exact hne (by rw [hk])
      · exact hpp_ne_three c₀ k₁ hcol
      · exact hpp_ne_one c₀ k₁ hcol
      · exact hpp_ne_zero c₀ k₁ hcol
      · exact hpp_ne_three c₀ k₂ hcol.symm
      · exact hne rfl
      · exact c₀.2 hcol.symm
      · exact hpp_zero_ne_three c₀ hcol.symm
      · exact hpp_ne_one c₀ k₂ hcol.symm
      · exact c₀.2 hcol
      · exact hne rfl
      · exact hpp_zero_ne_one c₀ hcol.symm
      · exact hpp_ne_zero c₀ k₂ hcol.symm
      · exact hpp_zero_ne_three c₀ hcol
      · exact hpp_zero_ne_one c₀ hcol
      · exact hne rfl
    · -- `Q₀` (side 0): NO piece has `rng` in `Q₀`!
      have h1' := hMAll1 (pieces p₁).idx ((pieces p₁).rng_sub h1); cases h1'
    · -- `Q₁` (side 1): only `qId`, `qRot`, `gamma`, `qExtra k`!
      have hmemQ1 : ∀ p : PieceIdx d hd g, (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q1 ∈ (pieces p).rng.1 →
          p = PieceIdx.qId ∨ p = PieceIdx.qRot ∨ p = PieceIdx.gamma ∨ ∃ k, p = PieceIdx.qExtra k := fun p hp => by
        cases p with
        | qId => exact Or.inl rfl
        | qRot => exact Or.inr (Or.inl rfl)
        | gamma => exact Or.inr (Or.inr (Or.inl rfl))
        | qExtra k => exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))
        | _ =>
          have hsub := (pieces _).rng_sub hp
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
          | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
      rcases hmemQ1 p₁ h1 with rfl | rfl | rfl | ⟨k₁, rfl⟩ <;>
      rcases hmemQ1 p₂ h2 with rfl | rfl | rfl | ⟨k₂, rfl⟩ <;>
      (try exact hne rfl) <;>
      · simp only [pieces, assembledPieces, cThree, Fin.ext_iff] at hcol
        first | omega | exact hne (congrArg PieceIdx.qExtra (Fin.ext (by omega)))

/-! #### Step 6: `assembledG`, `Regular d`, edge action, `Minimal`, `¬ HasInvariantProb`, `hDoubleCount` -/

def assembledG (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ColorGraph (AssembledV hd hm aT0 aT1 aU0 aU1 g B.C.P) (Fin (d + 1)) :=
  colorGraphOfPieces (assembledSide hd hm aT0 aT1 aU0 aU1 g) (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g)
    B.MAll B.hForAll B.hMAll0 B.hMAll1
    (assembledPieces hd hm aT0 aT1 aU0 aU1 g B)
    (assembledPieces_disj_dom hd hm aT0 aT1 aU0 aU1 g B)
    (assembledPieces_disj_rng hd hm aT0 aT1 aU0 aU1 g B)
    (assembledPieces_disj_same hd hm aT0 aT1 aU0 aU1 g B)

theorem assembledG_active_iff (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) (c : Fin (d + 1)) (x) :
    x ∈ (assembledG hd hm aT0 aT1 aU0 aU1 g B).active c ↔
      ∃ p : PieceIdx d hd g, (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).col = c ∧
        (x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).dom.1 ∨
         x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).rng.1) :=
  colorGraphOfPieces_active_iff _ _ _ _ _ _ _ _ _ _ c x

theorem assembledG_turn_dom (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (p : PieceIdx d hd g) {x} (hx : x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).dom.1) :
    (assembledG hd hm aT0 aT1 aU0 aU1 g B).turn (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).col x =
      ((B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).idx).equiv
        ⟨x, (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).sub_dom hx⟩).1 :=
  colorGraphOfPieces_turn_dom _ _ _ _ _ _ _ _ _ _ p hx

theorem assembledG_turn_rng (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (p : PieceIdx d hd g) {y} (hy : y ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).rng.1) :
    (assembledG hd hm aT0 aT1 aU0 aU1 g B).turn (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).col y =
      ((B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).idx).equiv.symm
        ⟨y, (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).rng_sub hy⟩).1 :=
  colorGraphOfPieces_turn_rng _ _ _ _ _ _ _ _ _ _ p hy


end ConcreteAssemblyProof
end Assembly
end Paper3
