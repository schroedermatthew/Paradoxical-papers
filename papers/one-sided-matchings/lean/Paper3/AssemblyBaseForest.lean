import Paper3.AssemblyVertex

/-!
# Paper 3, §7.1: Base forest family `baseM`, side invariants, embed-lift, and leaf lemmas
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
variable {P : Type} [TopologicalSpace P]

/-! ### 4. Base forest `M₀` and `IsForestFamily M₀` -/

/-- Base forest `M₀` on `AssembledV` (§7.1). -/
def baseM (L_Q : P ≃ₜ P) : BaseIdx d → NamedMatching (AssembledV hd hm aT0 aT1 aU0 aU1 g P)
  | BaseIdx.oldT0 c =>
      ClopenEmb.matchingOfColor (embT0 hd hm aT0 aT1 aU0 aU1 g)
        (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph c
  | BaseIdx.oldT1 c =>
      ClopenEmb.matchingOfColor (embT1 hd hm aT0 aT1 aU0 aU1 g)
        (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph c
  | BaseIdx.oldU0 c =>
      ClopenEmb.matchingOfColor (embU0 hd hm aT0 aT1 aU0 aU1 g)
        (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph c
  | BaseIdx.oldU1 c =>
      ClopenEmb.matchingOfColor (embU1 hd hm aT0 aT1 aU0 aU1 g)
        (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph c
  | BaseIdx.term0 =>
      ClopenEmb.matching (embOld0 hd hm aT0 aT1 aU0 aU1 g) (embR1 hd hm aT0 aT1 aU0 aU1 g)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (Set.disjoint_left.mpr fun _ h1 h2 => by
          rcases h1 with ⟨t | t, _, rfl⟩ <;> rcases h2 with ⟨_, _, h⟩ <;> cases h)
        (Homeomorph.refl _)
  | BaseIdx.term1 =>
      ClopenEmb.matching (embR0 hd hm aT0 aT1 aU0 aU1 g) (embOld1 hd hm aT0 aT1 aU0 aU1 g)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (Set.disjoint_left.mpr fun _ h1 h2 => by
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨t | t, _, h⟩ <;> cases h)
        (Homeomorph.refl _)
  | BaseIdx.qId =>
      ClopenEmb.matching (embQ0 hd hm aT0 aT1 aU0 aU1 g) (embQ1 hd hm aT0 aT1 aU0 aU1 g)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (Set.disjoint_left.mpr fun _ h1 h2 => by
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h)
        (Homeomorph.refl _)
  | BaseIdx.qRot =>
      ClopenEmb.matching (embQ0 hd hm aT0 aT1 aU0 aU1 g) (embQ1 hd hm aT0 aT1 aU0 aU1 g)
        ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (Set.disjoint_left.mpr fun _ h1 h2 => by
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h)
        { toFun := fun x => ⟨L_Q x.1, trivial⟩
          invFun := fun y => ⟨L_Q.symm y.1, trivial⟩
          left_inv := fun x => Subtype.ext (L_Q.left_inv x.1)
          right_inv := fun y => Subtype.ext (L_Q.right_inv y.1)
          continuous_toFun := Continuous.subtype_mk (L_Q.continuous.comp continuous_subtypeVal) _
          continuous_invFun := Continuous.subtype_mk (L_Q.symm.continuous.comp continuous_subtypeVal) _ }

theorem baseM_dom_side (L_Q : P ≃ₜ P) (i : BaseIdx d) :
    (baseM hd hm aT0 aT1 aU0 aU1 g L_Q i).dom.1 ⊆
      {x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = false} := by
  cases i with
  | oldT0 c => rintro _ ⟨x, ⟨_, h0⟩, rfl⟩; exact h0
  | oldT1 c => rintro _ ⟨x, ⟨_, h0⟩, rfl⟩; exact h0
  | oldU0 c => rintro _ ⟨x, ⟨_, h0⟩, rfl⟩; exact h0
  | oldU1 c => rintro _ ⟨x, ⟨_, h0⟩, rfl⟩; exact h0
  | term0 =>
    rintro _ ⟨t | t, _, rfl⟩
    · change levelSide false (t.1.1.1 RWord.nil).2.1 = false
      have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2
      simp [levelSide, ht]
    · change levelSide false (t.1.1.1 RWord.nil).2.1 = false
      have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2
      simp [levelSide, ht]
  | term1 => rintro _ ⟨_, _, rfl⟩; rfl
  | qId => rintro _ ⟨_, _, rfl⟩; rfl
  | qRot => rintro _ ⟨_, _, rfl⟩; rfl

theorem baseM_rng_side (L_Q : P ≃ₜ P) (i : BaseIdx d) :
    (baseM hd hm aT0 aT1 aU0 aU1 g L_Q i).rng.1 ⊆
      {x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = true} := by
  cases i with
  | oldT0 c => rintro _ ⟨x, ⟨_, h1⟩, rfl⟩; exact h1
  | oldT1 c => rintro _ ⟨x, ⟨_, h1⟩, rfl⟩; exact h1
  | oldU0 c => rintro _ ⟨x, ⟨_, h1⟩, rfl⟩; exact h1
  | oldU1 c => rintro _ ⟨x, ⟨_, h1⟩, rfl⟩; exact h1
  | term0 => rintro _ ⟨_, _, rfl⟩; rfl
  | term1 =>
    rintro _ ⟨t | t, _, rfl⟩
    · change levelSide true (t.1.1.1 RWord.nil).2.1 = true
      have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2
      simp [levelSide, ht]
    · change levelSide true (t.1.1.1 RWord.nil).2.1 = true
      have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2
      simp [levelSide, ht]
  | qId => rintro _ ⟨_, _, rfl⟩; rfl
  | qRot => rintro _ ⟨_, _, rfl⟩; rfl

/-- Helper: transporting a word on a summand embedded via `ClopenEmb` when every letter stays inside. -/
theorem isForestFamily_embed_lift {A B ιA ιB : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : ClopenEmb A B) (MA : ιA → NamedMatching A) (MB : ιB → NamedMatching B)
    (mapIdx : ιA → ιB) (_hmap_inj : Function.Injective mapIdx)
    (hmatch : ∀ i, MB (mapIdx i) =
      ClopenEmb.matching e e (MA i).dom (MA i).rng
        (Set.disjoint_image_of_injective e.inj (MA i).disj) (MA i).equiv)
    (hForA : IsForestFamily MA)
    (w : List (ιB × Bool)) (hwne : w ≠ []) (hwred : IsReduced w)
    (hw_in : ∀ ℓ ∈ w, ∃ i : ιA, ℓ.1 = mapIdx i)
    (a : A) (ha : e.toFun a ∈ (wordMap MB w).dom.1) :
    ((wordMap MB w).equiv ⟨e.toFun a, ha⟩).1 ≠ e.toFun a := by
  have hlift : ∀ (u : List (ιB × Bool)), (∀ ℓ ∈ u, ∃ i : ιA, ℓ.1 = mapIdx i) →
      ∃ uA : List (ιA × Bool), u = uA.map (fun ℓ => (mapIdx ℓ.1, ℓ.2)) ∧
        (IsReduced u → IsReduced uA) ∧
        ∀ (x : A) (hx : e.toFun x ∈ (wordMap MB u).dom.1),
          ∃ hxA : x ∈ (wordMap MA uA).dom.1,
            ((wordMap MB u).equiv ⟨e.toFun x, hx⟩).1 = e.toFun ((wordMap MA uA).equiv ⟨x, hxA⟩).1 := by
    intro u
    induction u with
    | nil => intro _; exact ⟨[], rfl, fun _ => trivial, fun x _ => ⟨trivial, rfl⟩⟩
    | cons ℓ rest ih =>
      intro hall
      obtain ⟨i, hi⟩ := hall ℓ (List.mem_cons_self ..)
      obtain ⟨rA, hreq, hrred, hreval⟩ := ih (fun ℓ' h' => hall ℓ' (List.mem_cons_of_mem _ h'))
      refine ⟨(i, ℓ.2) :: rA, by rw [List.map_cons, hreq, ← hi], ?_, ?_⟩
      · intro hred
        cases rA with
        | nil => trivial
        | cons ℓ' t =>
          have hred' : IsReduced (ℓ :: (ℓ' :: t).map (fun ℓ => (mapIdx ℓ.1, ℓ.2))) := hreq ▸ hred
          refine ⟨fun heq => hred'.1 ?_, hrred (hreq.symm ▸ hred'.2)⟩
          rcases ℓ with ⟨j, b⟩; rcases ℓ' with ⟨i', b'⟩
          dsimp only at hi
          simp only [invLetter, Prod.mk.injEq] at heq ⊢
          exact ⟨by rw [heq.1, hi], heq.2⟩
      · intro x hx
        have h1 := (ClopenPartialMap.mem_trans_dom (stepMap MB ℓ) (wordMap MB rest) (e.toFun x)).mp hx
        have hstep1 : ∃ hxA1 : x ∈ (stepMap MA (i, ℓ.2)).dom.1,
            ((stepMap MB ℓ).equiv ⟨e.toFun x, h1.1⟩).1 = e.toFun ((stepMap MA (i, ℓ.2)).equiv ⟨x, hxA1⟩).1 := by
          rcases ℓ with ⟨j, b⟩
          dsimp only at hi; subst hi
          have hmi := hmatch i
          cases b with
          | false =>
            have h1' : e.toFun x ∈ (ClopenEmb.matching e e (MA i).dom (MA i).rng
                (Set.disjoint_image_of_injective e.inj (MA i).disj) (MA i).equiv).dom.1 := hmi ▸ h1.1
            rcases h1' with ⟨x', hx', hxEq⟩
            have hxx : x' = x := e.inj hxEq
            subst x'
            refine ⟨hx', ?_⟩
            have hcast : ∀ (N₁ N₂ : NamedMatching B), N₁ = N₂ →
                ∀ (ha1 : e.toFun x ∈ N₁.dom.1) (ha2 : e.toFun x ∈ N₂.dom.1),
                  (N₁.equiv ⟨e.toFun x, ha1⟩).1 = (N₂.equiv ⟨e.toFun x, ha2⟩).1 := by
              rintro _ _ rfl _ _; rfl
            exact (hcast _ _ hmi h1.1 ⟨x, hx', rfl⟩).trans
              (ClopenEmb.matching_apply e e (MA i).dom (MA i).rng _ (MA i).equiv ⟨x, hx'⟩ ⟨x, hx', rfl⟩)
          | true =>
            have h1' : e.toFun x ∈ (ClopenEmb.matching e e (MA i).dom (MA i).rng
                (Set.disjoint_image_of_injective e.inj (MA i).disj) (MA i).equiv).rng.1 := hmi ▸ h1.1
            rcases h1' with ⟨x', hx', hxEq⟩
            have hxx : x' = x := e.inj hxEq
            subst x'
            refine ⟨hx', ?_⟩
            have hcast : ∀ (N₁ N₂ : NamedMatching B), N₁ = N₂ →
                ∀ (ha1 : e.toFun x ∈ N₁.rng.1) (ha2 : e.toFun x ∈ N₂.rng.1),
                  (N₁.equiv.symm ⟨e.toFun x, ha1⟩).1 = (N₂.equiv.symm ⟨e.toFun x, ha2⟩).1 := by
              rintro _ _ rfl _ _; rfl
            exact (hcast _ _ hmi h1.1 ⟨x, hx', rfl⟩).trans
              (ClopenEmb.matching_symm_apply e e (MA i).dom (MA i).rng _ (MA i).equiv ⟨x, hx'⟩ ⟨x, hx', rfl⟩)
        obtain ⟨hxA1, hstEq⟩ := hstep1
        have hy_rest : e.toFun ((stepMap MA (i, ℓ.2)).equiv ⟨x, hxA1⟩).1 ∈ (wordMap MB rest).dom.1 := hstEq ▸ h1.2
        obtain ⟨hyA, hyEq⟩ := hreval _ hy_rest
        refine ⟨(ClopenPartialMap.mem_trans_dom (stepMap MA (i, ℓ.2)) (wordMap MA rA) x).mpr ⟨hxA1, hyA⟩, ?_⟩
        change ((wordMap MB rest).equiv ⟨((stepMap MB ℓ).equiv ⟨e.toFun x, h1.1⟩).1, h1.2⟩).1 = _
        have hsub : (⟨((stepMap MB ℓ).equiv ⟨e.toFun x, h1.1⟩).1, h1.2⟩ : (wordMap MB rest).dom.1) =
            ⟨e.toFun ((stepMap MA (i, ℓ.2)).equiv ⟨x, hxA1⟩).1, hy_rest⟩ := Subtype.ext hstEq
        exact (congrArg (fun z => ((wordMap MB rest).equiv z).1) hsub).trans hyEq
  obtain ⟨wA, hwEq, hredA, hevalA⟩ := hlift w hw_in
  have hwA_ne : wA ≠ [] := fun h => hwne (by rw [hwEq, h]; rfl)
  obtain ⟨haA, haEq⟩ := hevalA a ha
  intro hfix
  rw [haEq] at hfix
  exact hForA wA hwA_ne (hredA hwred) a haA (e.inj hfix)

/-- **§7.1**: The vertices of `R₁` are leaves of the base forest `baseM`. The only step from such a
vertex goes back along `term0` to its terminal. -/
theorem baseM_leaf_R1 (L_Q : P ≃ₜ P)
    (ℓ : BaseIdx d × Bool) (t : Theta0 hd hm aT0 aT1 aU0 aU1 g)
    (ht : (embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t ∈
      (stepMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) ℓ).dom.1) :
    ℓ = (BaseIdx.term0, true) := by
  rcases ℓ with ⟨i, b⟩
  cases i <;> cases b <;> (try rfl) <;>
    · rcases ht with ⟨a, _, ha⟩
      first | cases ha | (rcases a with a | a <;> cases ha)

/-- **§7.1**: The vertices of `R₀` are leaves of `baseM` too. The only step from such a vertex goes
along `term1` to its terminal. -/
theorem baseM_leaf_R0 (L_Q : P ≃ₜ P)
    (ℓ : BaseIdx d × Bool) (t : Theta1 hd hm aT0 aT1 aU0 aU1 g)
    (ht : (embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t ∈
      (stepMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) ℓ).dom.1) :
    ℓ = (BaseIdx.term1, false) := by
  rcases ℓ with ⟨i, b⟩
  cases i <;> cases b <;> (try rfl) <;>
    · rcases ht with ⟨a, _, ha⟩
      first | cases ha | (rcases a with a | a <;> cases ha)

theorem baseM_no_J0 (L_Q : P ≃ₜ P)
    (ℓ : BaseIdx d × Bool) (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) :
    (embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t ∉
      (stepMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) ℓ).dom.1 := by
  rcases ℓ with ⟨i, b⟩; intro ht
  cases i <;> cases b <;>
    · rcases ht with ⟨a, _, ha⟩
      first | cases ha | (rcases a with a | a <;> cases ha)

theorem baseM_no_J1 (L_Q : P ≃ₜ P)
    (ℓ : BaseIdx d × Bool) (t : Theta1 hd hm aT0 aT1 aU0 aU1 g) :
    (embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t ∉
      (stepMap (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) ℓ).dom.1 := by
  rcases ℓ with ⟨i, b⟩; intro ht
  cases i <;> cases b <;>
    · rcases ht with ⟨a, _, ha⟩
      first | cases ha | (rcases a with a | a <;> cases ha)

end ConcreteAssembly
end Assembly
end Paper3
