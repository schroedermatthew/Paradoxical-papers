import Paper3.AssemblyReg0

/-!
# Paper 3, §7.2: Exact `d`-regularity of `assembledG` on side 1 (`assembled_regular_side1`)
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

theorem assembled_regular_side1 (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ∀ y, assembledSide hd hm aT0 aT1 aU0 aU1 g y = true →
      (Finset.univ.filter fun p : PieceIdx d hd g => y ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).rng.1).card = d := by
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  let MAll := B.MAll
  have hrng_full := assembledPieces_rng_full hd hm aT0 aT1 aU0 aU1 g B
  have hrng_term0 := assembledPieces_rng_term0 hd hm aT0 aT1 aU0 aU1 g B
  have hrng_term1 := assembledPieces_rng_term1 hd hm aT0 aT1 aU0 aU1 g B
  intro y hy1
  change (Finset.univ.filter fun p : PieceIdx d hd g => y ∈ (pieces p).rng.1).card = d
  ·
      rcases y with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
      · -- `T₀` (side 1): always nonterminal, `d` old colors!
        have hnt : (xT0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT0.1.1 RWord.nil).2.1.2
          have hne : (xT0.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide false (xT0.1.1 RWord.nil).2.1 = true at hy1; simp [levelSide, h] at hy1
          omega
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embT0 ..).toFun xT0 ∈ (pieces p).rng.1) =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              xT0 ∈ (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.active c).image PieceIdx.oldT0 := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hp
            cases p with
            | oldT0 c =>
              have hsub := (pieces (PieceIdx.oldT0 c)).rng_sub hp
              rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨c, (embT0 ..).inj hEq ▸ ha, rfl⟩
            | _ =>
              have hsub := (pieces _).rng_sub hp
              first
              | (rcases hsub with ⟨_, _, h⟩; cases h)
              | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
              | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
              | (rcases hsub with ⟨_, h⟩; cases h)
          · rintro ⟨c, hc, rfl⟩
            rw [hrng_full (PieceIdx.oldT0 c) rfl]; exact ⟨xT0, ⟨hc, hy1⟩, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
        have hst := xT0.2.1.2.2.2.2 RWord.nil xT0.2.1.1
        rw [card_active_eq_visStar_T xT0]
        exact partialVisStar_card_nonterm hd hst hnt
      · -- `T₁` (side 1): `d` if nonterminal, `(d - 1) + 1 = d` if terminal!
        let S_old : Finset (PieceIdx d hd g) :=
          (Finset.univ.filter fun c : Fin (d + 1) =>
            xT1 ∈ (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.active c).image PieceIdx.oldT1
        have hcard_old : S_old.card =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt xT1.1.1 RWord.nil).2 c |>.isRight).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
          exact card_active_eq_visStar_T xT1
        have hst := xT1.2.1.2.2.2.2 RWord.nil xT1.2.1.1
        by_cases htm : (xT1.1.1 RWord.nil).2.1.1 = 2 * m
        · let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT1, htm⟩),
            (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT1, htm⟩)).1⟩
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embT1 ..).toFun xT1 ∈ (pieces p).rng.1) =
              insert (PieceIdx.term1 c₀) S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p with
              | oldT1 c =>
                have hsub := (pieces (PieceIdx.oldT1 c)).rng_sub hp
                rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; right; exact ⟨c, (embT1 ..).inj hEq ▸ ha, rfl⟩
              | term1 c =>
                rw [hrng_term1 c] at hp
                rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
                · have := (embT1 ..).inj hEq; subst this; left; exact congrArg PieceIdx.term1 (Subtype.ext hc.symm)
                · cases hEq
              | _ =>
                have hsub := (pieces _).rng_sub hp
                first
                | (rcases hsub with ⟨_, _, h⟩; cases h)
                | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
                | (rcases hsub with ⟨_, h⟩; cases h)
            · rintro (rfl | ⟨c, hc, rfl⟩)
              · rw [hrng_term1 c₀]; exact ⟨Sum.inl ⟨xT1, htm⟩, rfl, rfl⟩
              · rw [hrng_full (PieceIdx.oldT1 c) rfl]; exact ⟨xT1, ⟨hc, hy1⟩, rfl⟩
          have hnot : PieceIdx.term1 c₀ ∉ S_old := by simp only [S_old, Finset.mem_image]; rintro ⟨_, _, h⟩; cases h
          refine (congrArg Finset.card hEq).trans ?_
          rw [Finset.card_insert_of_notMem hnot, hcard_old, partialVisStar_card_term hst htm]; omega
        · have hnt : (xT1.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xT1.1.1 RWord.nil).2.1.2; omega
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embT1 ..).toFun xT1 ∈ (pieces p).rng.1) = S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p with
              | oldT1 c =>
                have hsub := (pieces (PieceIdx.oldT1 c)).rng_sub hp
                rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨c, (embT1 ..).inj hEq ▸ ha, rfl⟩
              | term1 c =>
                rw [hrng_term1 c] at hp
                rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), _, hEq⟩
                · have := (embT1 ..).inj hEq; subst this; exact (htm ha).elim
                · cases hEq
              | _ =>
                have hsub := (pieces _).rng_sub hp
                first
                | (rcases hsub with ⟨_, _, h⟩; cases h)
                | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
                | (rcases hsub with ⟨_, h⟩; cases h)
            · rintro ⟨c, hc, rfl⟩; rw [hrng_full (PieceIdx.oldT1 c) rfl]; exact ⟨xT1, ⟨hc, hy1⟩, rfl⟩
          refine (congrArg Finset.card hEq).trans ?_
          rw [hcard_old, partialVisStar_card_nonterm hd hst hnt]
      · -- `U₀` (side 1): always nonterminal, `d` old colors!
        have hnt : (xU0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU0.1.1 RWord.nil).2.1.2
          have hne : (xU0.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide false (xU0.1.1 RWord.nil).2.1 = true at hy1; simp [levelSide, h] at hy1
          omega
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embU0 ..).toFun xU0 ∈ (pieces p).rng.1) =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              xU0 ∈ (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.active c).image PieceIdx.oldU0 := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hp; cases p with
            | oldU0 c =>
              have hsub := (pieces (PieceIdx.oldU0 c)).rng_sub hp
              rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨c, (embU0 ..).inj hEq ▸ ha, rfl⟩
            | _ =>
              have hsub := (pieces _).rng_sub hp
              first
              | (rcases hsub with ⟨_, _, h⟩; cases h)
              | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
              | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
              | (rcases hsub with ⟨_, h⟩; cases h)
          · rintro ⟨c, hc, rfl⟩; rw [hrng_full (PieceIdx.oldU0 c) rfl]; exact ⟨xU0, ⟨hc, hy1⟩, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
        have hst := (xU0.2.1.2.2.2.2 RWord.nil xU0.2.1.1).1
        rw [card_active_eq_visStar_U xU0]
        exact partialVisStar_card_nonterm hd hst hnt
      · -- `U₁` (side 1): `d` if nonterminal, `(d - 1) + 1 = d` if terminal!
        let S_old : Finset (PieceIdx d hd g) :=
          (Finset.univ.filter fun c : Fin (d + 1) =>
            xU1 ∈ (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.active c).image PieceIdx.oldU1
        have hcard_old : S_old.card =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              ((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
                ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt xU1.1.1 RWord.nil)).2 c |>.isRight).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
          exact card_active_eq_visStar_U xU1
        have hst := (xU1.2.1.2.2.2.2 RWord.nil xU1.2.1.1).1
        by_cases htm : (xU1.1.1 RWord.nil).2.1.1 = 2 * m
        · let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU1, htm⟩),
            (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU1, htm⟩)).1⟩
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embU1 ..).toFun xU1 ∈ (pieces p).rng.1) =
              insert (PieceIdx.term1 c₀) S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p with
              | oldU1 c =>
                have hsub := (pieces (PieceIdx.oldU1 c)).rng_sub hp
                rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; right; exact ⟨c, (embU1 ..).inj hEq ▸ ha, rfl⟩
              | term1 c =>
                rw [hrng_term1 c] at hp
                rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
                · cases hEq
                · have := (embU1 ..).inj hEq; subst this; left; exact congrArg PieceIdx.term1 (Subtype.ext hc.symm)
              | _ =>
                have hsub := (pieces _).rng_sub hp
                first
                | (rcases hsub with ⟨_, _, h⟩; cases h)
                | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
                | (rcases hsub with ⟨_, h⟩; cases h)
            · rintro (rfl | ⟨c, hc, rfl⟩)
              · rw [hrng_term1 c₀]; exact ⟨Sum.inr ⟨xU1, htm⟩, rfl, rfl⟩
              · rw [hrng_full (PieceIdx.oldU1 c) rfl]; exact ⟨xU1, ⟨hc, hy1⟩, rfl⟩
          have hnot : PieceIdx.term1 c₀ ∉ S_old := by simp only [S_old, Finset.mem_image]; rintro ⟨_, _, h⟩; cases h
          refine (congrArg Finset.card hEq).trans ?_
          rw [Finset.card_insert_of_notMem hnot, hcard_old, partialVisStar_card_term hst htm]; omega
        · have hnt : (xU1.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xU1.1.1 RWord.nil).2.1.2; omega
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embU1 ..).toFun xU1 ∈ (pieces p).rng.1) = S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p with
              | oldU1 c =>
                have hsub := (pieces (PieceIdx.oldU1 c)).rng_sub hp
                rcases hsub with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨c, (embU1 ..).inj hEq ▸ ha, rfl⟩
              | term1 c =>
                rw [hrng_term1 c] at hp
                rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), _, hEq⟩
                · cases hEq
                · have := (embU1 ..).inj hEq; subst this; exact (htm ha).elim
              | _ =>
                have hsub := (pieces _).rng_sub hp
                first
                | (rcases hsub with ⟨_, _, h⟩; cases h)
                | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
                | (rcases hsub with ⟨_, h⟩; cases h)
            · rintro ⟨c, hc, rfl⟩; rw [hrng_full (PieceIdx.oldU1 c) rfl]; exact ⟨xU1, ⟨hc, hy1⟩, rfl⟩
          refine (congrArg Finset.card hEq).trans ?_
          rw [hcard_old, partialVisStar_card_nonterm hd hst hnt]
      · -- `R₁` (side 1): `{term0 c₀, beta} ∪ {rj0 k c₀ z₀ | k : Fin (d - 2)}` → `2 + (d - 2) = d`!
        let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tR1, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tR1).1⟩
        let z₀ : GBox g := theta0Deficit hd hm aT0 aT1 aU0 aU1 g tR1
        let S := insert (PieceIdx.term0 c₀) (insert PieceIdx.beta
          (Finset.univ.image fun k : Fin (d - 2) => PieceIdx.rj0 k c₀ z₀))
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embR1 ..).toFun tR1 ∈ (pieces p).rng.1) = S := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hp; cases p with
            | term0 c =>
              rw [hrng_term0 c] at hp
              rcases hp with ⟨t', ht', hEq⟩; have := (embR1 ..).inj hEq; subst this
              exact Or.inl (congrArg PieceIdx.term0 (Subtype.ext ht'.symm))
            | rj0 k c z =>
              have hsub := (pieces (PieceIdx.rj0 k c z)).rng_sub hp
              rcases hsub with ⟨t', ht', hEq⟩; have := (embR1 ..).inj hEq; subst this
              exact Or.inr (Or.inr ⟨k, by rw [show c = c₀ from Subtype.ext ht'.1.symm, show z = z₀ from ht'.2.symm]⟩)
            | beta => exact Or.inr (Or.inl rfl)
            | _ =>
              have hsub := (pieces _).rng_sub hp
              first
              | (rcases hsub with ⟨_, _, h⟩; cases h)
              | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
              | (rcases hsub with ⟨_, h⟩; cases h)
          · rintro (rfl | rfl | ⟨k, rfl⟩)
            · rw [hrng_term0 c₀]; exact ⟨tR1, rfl, rfl⟩
            · rw [hrng_full PieceIdx.beta rfl]; exact Or.inl ⟨tR1, rfl⟩
            · rw [hrng_full (PieceIdx.rj0 k c₀ z₀) rfl]; exact ⟨tR1, ⟨rfl, rfl⟩, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
        omega
      · cases hy1
      · cases hy1
      · -- `J₁` (side 1): `{beta, α_piece} ∪ {rj1 k c₀ z₀ | k : Fin (d - 2)}` → `2 + (d - 2) = d`!
        let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tJ1, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tJ1).1⟩
        let z₀ : GBox g := theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1
        have hmem_α : (embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun tJ1 ∈ (MAll (Sum.inr (NewIdx.alpha c₀ z₀))).rng.1 :=
          ⟨tJ1, ⟨rfl, rfl⟩, rfl⟩
        let pre := ((MAll (Sum.inr (NewIdx.alpha c₀ z₀))).equiv.symm ⟨(embJ1 ..).toFun tJ1, hmem_α⟩)
        -- Either `pre.1 ∈ J₀(c₀, z₀)` (`alphaJ0 c₀ z₀`), or `z₀ = 0 ∧ pre.1 ∈ R₀(c₀)` (`alphaR0 c₀`)!
        let αPiece : PieceIdx d hd g :=
          if pre.1 ∈ ((embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c₀ z₀)).1
          then PieceIdx.alphaJ0 c₀ z₀ else PieceIdx.alphaR0 c₀
        have hα_in : (embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun tJ1 ∈ (pieces αPiece).rng.1 := by
          by_cases hJ : pre.1 ∈ ((embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c₀ z₀)).1
          · simp only [αPiece, hJ, ↓reduceIte]
            rw [ColoredPiece.mem_rng_iff]; exact ⟨hmem_α, hJ⟩
          · simp only [αPiece, hJ, ↓reduceIte]
            have hpre := pre.2
            change pre.1 ∈ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c₀ z₀)).1 at hpre
            dsimp only [newDom] at hpre
            by_cases hz0 : z₀ = visBoxZero g
            · simp only [hz0, ↓reduceIte] at hpre
              have hR : pre.1 ∈ ((embR0 ..).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c₀)).1 := hpre.resolve_right (hz0 ▸ hJ)
              rw [ColoredPiece.mem_rng_iff]
              have hmem0 : (embJ1 ..).toFun tJ1 ∈ (MAll (Sum.inr (NewIdx.alpha c₀ (visBoxZero g)))).rng.1 :=
                hz0 ▸ hmem_α
              refine ⟨hmem0, ?_⟩
              have hcast : ∀ z', z' = z₀ → ∀ (h' : (embJ1 ..).toFun tJ1 ∈ (MAll (Sum.inr (NewIdx.alpha c₀ z'))).rng.1),
                  ((MAll (Sum.inr (NewIdx.alpha c₀ z'))).equiv.symm ⟨_, h'⟩).1 = pre.1 := by
                rintro _ rfl _; rfl
              have hcast' : ((B.MAll (pieces (PieceIdx.alphaR0 c₀)).idx).equiv.symm ⟨(embJ1 ..).toFun tJ1, hmem0⟩).1 = pre.1 :=
                hcast (visBoxZero g) hz0.symm hmem0
              rw [hcast']; exact hR
            · simp only [hz0, ↓reduceIte] at hpre; exact (hJ hpre).elim
        let S := insert PieceIdx.beta (insert αPiece (Finset.univ.image fun k : Fin (d - 2) => PieceIdx.rj1 k c₀ z₀))
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embJ1 ..).toFun tJ1 ∈ (pieces p).rng.1) = S := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hp; cases p with
            | rj1 k c z =>
              have hsub := (pieces (PieceIdx.rj1 k c z)).rng_sub hp
              rcases hsub with ⟨t', ht', hEq⟩; have := (embJ1 ..).inj hEq; subst this
              exact Or.inr (Or.inr ⟨k, by rw [show c = c₀ from Subtype.ext ht'.1.symm, show z = z₀ from ht'.2.symm]⟩)
            | beta => exact Or.inl rfl
            | alphaJ0 c z =>
              have hsub := (pieces (PieceIdx.alphaJ0 c z)).rng_sub hp
              rcases hsub with ⟨t', ht', hEq⟩; have := (embJ1 ..).inj hEq; subst this
              have hc' : c = c₀ := Subtype.ext ht'.1.symm
              have hz' : z = z₀ := ht'.2.symm
              subst hc'; subst hz'
              have hJ : pre.1 ∈ ((embJ0 ..).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c₀ z₀)).1 :=
                ((ColoredPiece.mem_rng_iff ..).mp hp).2
              exact Or.inr (Or.inl (by simp [αPiece, hJ]))
            | alphaR0 c =>
              have hsub := (pieces (PieceIdx.alphaR0 c)).rng_sub hp
              rcases (pieces (PieceIdx.alphaR0 c)).rng_sub hp with ⟨t', ht', hEq⟩
              have ht'eq : t' = tJ1 := (embJ1 ..).inj hEq; subst ht'eq
              have hc' : c = c₀ := Subtype.ext ht'.1.symm
              have hz' : visBoxZero g = z₀ := ht'.2.symm
              subst hc'
              have hR : ((MAll (Sum.inr (NewIdx.alpha c₀ (visBoxZero g)))).equiv.symm ⟨_, hsub⟩).1 ∈
                  ((embR0 ..).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c₀)).1 :=
                ((ColoredPiece.mem_rng_iff ..).mp hp).2
              have hcast : ∀ z', z' = z₀ → ∀ (h' : (embJ1 ..).toFun t' ∈ (MAll (Sum.inr (NewIdx.alpha c₀ z'))).rng.1),
                  ((MAll (Sum.inr (NewIdx.alpha c₀ z'))).equiv.symm ⟨_, h'⟩).1 = pre.1 := by
                rintro _ rfl _; rfl
              rw [hcast (visBoxZero g) hz' hsub] at hR
              have hnotJ : pre.1 ∉ ((embJ0 ..).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c₀ z₀)).1 := by
                rintro ⟨_, _, h⟩; rcases hR with ⟨_, _, h'⟩; rw [← h'] at h; cases h
              exact Or.inr (Or.inl (by simp [αPiece, hnotJ]))
            | _ =>
              have hsub := (pieces _).rng_sub hp
              first
              | (rcases hsub with ⟨_, _, h⟩; cases h)
              | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
              | (rcases hsub with ⟨_, h⟩; cases h)
          · rintro (rfl | rfl | ⟨k, rfl⟩)
            · rw [hrng_full PieceIdx.beta rfl]; exact Or.inr ⟨tJ1, rfl⟩
            · exact hα_in
            · rw [hrng_full (PieceIdx.rj1 k c₀ z₀) rfl]; exact ⟨tJ1, ⟨rfl, rfl⟩, rfl⟩
        have hα_ne_beta : PieceIdx.beta ≠ αPiece := by dsimp [αPiece]; split_ifs <;> simp
        have hα_not_rj : αPiece ∉ Finset.univ.image (fun k : Fin (d - 2) => PieceIdx.rj1 k c₀ z₀) := by
          dsimp [αPiece]; split_ifs <;> simp
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_insert_of_notMem (by simp [hα_ne_beta]),
            Finset.card_insert_of_notMem hα_not_rj,
            Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
        omega
      · cases hy1
      · -- `Q₁` (side 1): `{qId, qRot, gamma} ∪ {qExtra k | k : Fin (d - 3)}` → `3 + (d - 3) = d`!
        let S : Finset (PieceIdx d hd g) := insert PieceIdx.qId (insert PieceIdx.qRot (insert PieceIdx.gamma
          (Finset.univ.image PieceIdx.qExtra)))
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embQ1 ..).toFun q1 ∈ (pieces p).rng.1) = S := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hp; cases p with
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
          · rintro (rfl | rfl | rfl | ⟨k, rfl⟩)
            · rw [hrng_full PieceIdx.qId rfl]; exact ⟨q1, trivial, rfl⟩
            · rw [hrng_full PieceIdx.qRot rfl]; exact ⟨q1, trivial, rfl⟩
            · rw [hrng_full PieceIdx.gamma rfl]; exact ⟨q1, rfl⟩
            · rw [hrng_full (PieceIdx.qExtra k) rfl]; exact ⟨q1, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
        omega


end ConcreteAssemblyProof
end Assembly
end Paper3
