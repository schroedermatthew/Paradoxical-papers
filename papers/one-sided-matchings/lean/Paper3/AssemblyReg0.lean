import Paper3.AssemblyPiecesGraph

/-!
# Paper 3, §7.2: Exact `d`-regularity of `assembledG` on side 0 (`assembled_regular_side0`)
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

theorem assembled_regular_side0 (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ∀ x, assembledSide hd hm aT0 aT1 aU0 aU1 g x = false →
      (Finset.univ.filter fun p : PieceIdx d hd g => x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).dom.1).card = d := by
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  intro x hx0
  change (Finset.univ.filter fun p : PieceIdx d hd g => x ∈ (pieces p).dom.1).card = d
  ·
      rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
      · -- `T₀` (side 0): `d` old colors if nonterminal, `(d - 1) + 1 = d` if terminal!
        let S_old : Finset (PieceIdx d hd g) :=
          (Finset.univ.filter fun c : Fin (d + 1) =>
            xT0 ∈ (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.active c).image PieceIdx.oldT0
        have hcard_old : S_old.card =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt xT0.1.1 RWord.nil).2 c |>.isRight).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
          exact card_active_eq_visStar_T xT0
        have hst := xT0.2.1.2.2.2.2 RWord.nil xT0.2.1.1
        by_cases htm : (xT0.1.1 RWord.nil).2.1.1 = 2 * m
        · let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT0, htm⟩),
            (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT0, htm⟩)).1⟩
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embT0 ..).toFun xT0 ∈ (pieces p).dom.1) =
              insert (PieceIdx.term0 c₀) S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p <;> simp only [pieces] at hp
              · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; right; exact ⟨_, (embT0 ..).inj hEq ▸ ha, rfl⟩
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
                · have := (embT0 ..).inj hEq; subst this; left; exact congrArg PieceIdx.term0 (Subtype.ext hc.symm)
                · cases hEq
              all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
            · rintro (rfl | ⟨c, hc, rfl⟩)
              · exact ⟨Sum.inl ⟨xT0, htm⟩, rfl, rfl⟩
              · exact ⟨xT0, ⟨hc, hx0⟩, rfl⟩
          have hnot : PieceIdx.term0 c₀ ∉ S_old := by
            simp only [S_old, Finset.mem_image]; rintro ⟨_, _, h⟩; cases h
          refine (congrArg Finset.card hEq).trans ?_
          rw [Finset.card_insert_of_notMem hnot, hcard_old, partialVisStar_card_term hst htm]; omega
        · have hnt : (xT0.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xT0.1.1 RWord.nil).2.1.2; omega
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embT0 ..).toFun xT0 ∈ (pieces p).dom.1) = S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p <;> simp only [pieces] at hp
              · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨_, (embT0 ..).inj hEq ▸ ha, rfl⟩
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), _, hEq⟩
                · have := (embT0 ..).inj hEq; subst this; exact (htm ha).elim
                · cases hEq
              all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
            · rintro ⟨c, hc, rfl⟩; exact ⟨xT0, ⟨hc, hx0⟩, rfl⟩
          refine (congrArg Finset.card hEq).trans ?_
          rw [hcard_old, partialVisStar_card_nonterm hd hst hnt]
      · -- `T₁` (side 0): always nonterminal, so exactly `d` old colors!
        have hnt : (xT1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT1.1.1 RWord.nil).2.1.2
          have hne : (xT1.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide true (xT1.1.1 RWord.nil).2.1 = false at hx0; simp [levelSide, h] at hx0
          omega
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embT1 ..).toFun xT1 ∈ (pieces p).dom.1) =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              xT1 ∈ (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.active c).image PieceIdx.oldT1 := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hp; cases p <;> simp only [pieces] at hp
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨_, (embT1 ..).inj hEq ▸ ha, rfl⟩
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
            all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
          · rintro ⟨c, hc, rfl⟩; exact ⟨xT1, ⟨hc, hx0⟩, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
        have hst := xT1.2.1.2.2.2.2 RWord.nil xT1.2.1.1
        rw [card_active_eq_visStar_T xT1]
        exact partialVisStar_card_nonterm hd hst hnt
      · -- `U₀` (side 0): `d` if nonterminal, `(d - 1) + 1 = d` if terminal!
        let S_old : Finset (PieceIdx d hd g) :=
          (Finset.univ.filter fun c : Fin (d + 1) =>
            xU0 ∈ (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.active c).image PieceIdx.oldU0
        have hcard_old : S_old.card =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
                ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt xU0.1.1 RWord.nil)).2 c |>.isRight).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
          exact card_active_eq_visStar_U xU0
        have hst := (xU0.2.1.2.2.2.2 RWord.nil xU0.2.1.1).1
        by_cases htm : (xU0.1.1 RWord.nil).2.1.1 = 2 * m
        · let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU0, htm⟩),
            (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU0, htm⟩)).1⟩
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embU0 ..).toFun xU0 ∈ (pieces p).dom.1) =
              insert (PieceIdx.term0 c₀) S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p <;> simp only [pieces] at hp
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; right; exact ⟨_, (embU0 ..).inj hEq ▸ ha, rfl⟩
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
                · cases hEq
                · have := (embU0 ..).inj hEq; subst this; left; exact congrArg PieceIdx.term0 (Subtype.ext hc.symm)
              all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
            · rintro (rfl | ⟨c, hc, rfl⟩)
              · exact ⟨Sum.inr ⟨xU0, htm⟩, rfl, rfl⟩
              · exact ⟨xU0, ⟨hc, hx0⟩, rfl⟩
          have hnot : PieceIdx.term0 c₀ ∉ S_old := by simp only [S_old, Finset.mem_image]; rintro ⟨_, _, h⟩; cases h
          refine (congrArg Finset.card hEq).trans ?_
          rw [Finset.card_insert_of_notMem hnot, hcard_old, partialVisStar_card_term hst htm]; omega
        · have hnt : (xU0.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xU0.1.1 RWord.nil).2.1.2; omega
          have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embU0 ..).toFun xU0 ∈ (pieces p).dom.1) = S_old := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_old, Finset.mem_image]
            constructor
            · intro hp; cases p <;> simp only [pieces] at hp
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨_, (embU0 ..).inj hEq ▸ ha, rfl⟩
              · rcases hp with ⟨_, _, h⟩; cases h
              · rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), _, hEq⟩
                · cases hEq
                · have := (embU0 ..).inj hEq; subst this; exact (htm ha).elim
              all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
            · rintro ⟨c, hc, rfl⟩; exact ⟨xU0, ⟨hc, hx0⟩, rfl⟩
          refine (congrArg Finset.card hEq).trans ?_
          rw [hcard_old, partialVisStar_card_nonterm hd hst hnt]
      · -- `U₁` (side 0): always nonterminal, `d` old colors!
        have hnt : (xU1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU1.1.1 RWord.nil).2.1.2
          have hne : (xU1.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide true (xU1.1.1 RWord.nil).2.1 = false at hx0; simp [levelSide, h] at hx0
          omega
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embU1 ..).toFun xU1 ∈ (pieces p).dom.1) =
            (Finset.univ.filter fun c : Fin (d + 1) =>
              xU1 ∈ (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.active c).image PieceIdx.oldU1 := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hp; cases p <;> simp only [pieces] at hp
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; exact ⟨_, (embU1 ..).inj hEq ▸ ha, rfl⟩
            · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
            all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
          · rintro ⟨c, hc, rfl⟩; exact ⟨xU1, ⟨hc, hx0⟩, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
        have hst := (xU1.2.1.2.2.2.2 RWord.nil xU1.2.1.1).1
        rw [card_active_eq_visStar_U xU1]
        exact partialVisStar_card_nonterm hd hst hnt
      · cases hx0
      · -- `R₀` (side 0): `{term1 c₀, alphaR0 c₀} ∪ {rj1 k c₀ z₀ | k : Fin (d - 2)}` → `2 + (d - 2) = d`!
        let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tR0, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tR0).1⟩
        let z₀ : GBox g := theta1Deficit hd hm aT0 aT1 aU0 aU1 g tR0
        let S := insert (PieceIdx.term1 c₀) (insert (PieceIdx.alphaR0 c₀)
          (Finset.univ.image fun k : Fin (d - 2) => PieceIdx.rj1 k c₀ z₀))
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embR0 ..).toFun tR0 ∈ (pieces p).dom.1) = S := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hp; cases p <;> simp only [pieces] at hp
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
            · rcases hp with ⟨t', ht', hEq⟩; have := (embR0 ..).inj hEq; subst this
              exact Or.inl (congrArg PieceIdx.term1 (Subtype.ext ht'.symm))
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨t', ht', hEq⟩; have := (embR0 ..).inj hEq; subst this
              exact Or.inr (Or.inr ⟨_, by rw [show _ = c₀ from Subtype.ext ht'.1.symm, show _ = z₀ from ht'.2.symm]⟩)
            · rcases hp with ⟨_, h⟩; cases h
            · rcases hp with ⟨_, h⟩; cases h
            · rcases hp with ⟨_, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨t', ht', hEq⟩; have := (embR0 ..).inj hEq; subst this
              exact Or.inr (Or.inl (congrArg PieceIdx.alphaR0 (Subtype.ext ht'.symm)))
          · rintro (rfl | rfl | ⟨k, rfl⟩)
            · exact ⟨tR0, rfl, rfl⟩
            · exact ⟨tR0, rfl, rfl⟩
            · exact ⟨tR0, ⟨rfl, rfl⟩, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
        omega
      · -- `J₀` (side 0): `{gamma, alphaJ0 c₀ z₀} ∪ {rj0 k c₀ z₀ | k : Fin (d - 2)}` → `2 + (d - 2) = d`!
        let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tJ0, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tJ0).1⟩
        let z₀ : GBox g := theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0
        let S := insert PieceIdx.gamma (insert (PieceIdx.alphaJ0 c₀ z₀)
          (Finset.univ.image fun k : Fin (d - 2) => PieceIdx.rj0 k c₀ z₀))
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embJ0 ..).toFun tJ0 ∈ (pieces p).dom.1) = S := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hp; cases p <;> simp only [pieces] at hp
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨t', ht', hEq⟩; have := (embJ0 ..).inj hEq; subst this
              exact Or.inr (Or.inr ⟨_, by rw [show _ = c₀ from Subtype.ext ht'.1.symm, show _ = z₀ from ht'.2.symm]⟩)
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, h⟩; cases h
            · rcases hp with ⟨_, h⟩; cases h
            · exact Or.inl rfl
            · rcases hp with ⟨t', ht', hEq⟩; have := (embJ0 ..).inj hEq; subst this
              exact Or.inr (Or.inl (by rw [show _ = c₀ from Subtype.ext ht'.1.symm, show _ = z₀ from ht'.2.symm]))
            · rcases hp with ⟨_, _, h⟩; cases h
          · rintro (rfl | rfl | ⟨k, rfl⟩)
            · exact ⟨tJ0, rfl⟩
            · exact ⟨tJ0, ⟨rfl, rfl⟩, rfl⟩
            · exact ⟨tJ0, ⟨rfl, rfl⟩, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
        omega
      · cases hx0
      · -- `Q₀` (side 0): `{qId, qRot, beta} ∪ {qExtra k | k : Fin (d - 3)}` → `3 + (d - 3) = d`!
        let S : Finset (PieceIdx d hd g) := insert PieceIdx.qId (insert PieceIdx.qRot (insert PieceIdx.beta
          (Finset.univ.image PieceIdx.qExtra)))
        have hEq : Finset.univ.filter (fun p : PieceIdx d hd g => (embQ0 ..).toFun q0 ∈ (pieces p).dom.1) = S := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hp; cases p <;> simp only [pieces] at hp
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rcases hp with ⟨_, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
            · rcases hp with ⟨_, _, h⟩; cases h
          · rintro (rfl | rfl | rfl | ⟨k, rfl⟩)
            · exact ⟨q0, trivial, rfl⟩
            · exact ⟨q0, trivial, rfl⟩
            · exact ⟨q0, rfl⟩
            · exact ⟨q0, rfl⟩
        refine (congrArg Finset.card hEq).trans ?_
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
        omega
      · cases hx0


end ConcreteAssemblyProof
end Assembly
end Paper3
