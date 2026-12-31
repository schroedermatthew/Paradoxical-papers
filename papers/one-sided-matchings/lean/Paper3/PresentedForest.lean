import Paper3.AvoidingHomeo

/-!
# Paper 3, Appendix B.1: Forests presented by finitely many named clopen matchings

Defines `NamedMatching`, partial-map composition `ClopenPartialMap.{symm,refl,trans}`,
reduced words `IsReduced`, word action `wordMap`, `IsForestFamily`, and adding/deleting a
named matching (`extendM`, `deleteCellM`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-! ### 5. Presented forests, reduced words, and Lemma B.1 -/

/-- A named clopen matching on `X`: a homeomorphism between two disjoint clopen subsets
`dom, rng ⊆ X` (Appendix B.1). -/
structure NamedMatching (X : Type*) [TopologicalSpace X] where
  dom : {S : Set X // IsClopen S}
  rng : {S : Set X // IsClopen S}
  disj : Disjoint dom.1 rng.1
  equiv : dom.1 ≃ₜ rng.1

/-- Invert a `ClopenPartialMap`. -/
def ClopenPartialMap.symm {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : ClopenPartialMap A B) : ClopenPartialMap B A where
  dom := φ.rng
  rng := φ.dom
  equiv := φ.equiv.symm

/-- Identity `ClopenPartialMap` on `X`. -/
def ClopenPartialMap.refl (X : Type*) [TopologicalSpace X] : ClopenPartialMap X X where
  dom := ⟨Set.univ, isClopen_univ⟩
  rng := ⟨Set.univ, isClopen_univ⟩
  equiv := Homeomorph.refl _

/-- Compose two `ClopenPartialMap`s: first `φ : A ⇀ B`, then `ψ : B ⇀ C`. -/
def ClopenPartialMap.trans {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (φ : ClopenPartialMap A B) (ψ : ClopenPartialMap B C) :
    ClopenPartialMap A C :=
  let D : Set A := Subtype.val '' (φ.equiv ⁻¹' (Subtype.val ⁻¹' ψ.dom.1))
  let R : Set C := Subtype.val '' (ψ.equiv.symm ⁻¹' (Subtype.val ⁻¹' φ.rng.1))
  have hD0 : IsClopen (φ.equiv ⁻¹' (Subtype.val ⁻¹' ψ.dom.1)) :=
    (ψ.dom.2.preimage continuous_subtypeVal).preimage φ.equiv.continuous
  have hR0 : IsClopen (ψ.equiv.symm ⁻¹' (Subtype.val ⁻¹' φ.rng.1)) :=
    (φ.rng.2.preimage continuous_subtypeVal).preimage ψ.equiv.symm.continuous
  have hD : IsClopen D := ⟨φ.dom.2.isClosed.isClosedMap_subtypeVal _ hD0.isClosed,
    φ.dom.2.isOpen.isOpenMap_subtypeVal _ hD0.isOpen⟩
  have hR : IsClopen R := ⟨ψ.rng.2.isClosed.isClosedMap_subtypeVal _ hR0.isClosed,
    ψ.rng.2.isOpen.isOpenMap_subtypeVal _ hR0.isOpen⟩
  have hD_iff : ∀ x : A, x ∈ D ↔ ∃ hx : x ∈ φ.dom.1, (φ.equiv ⟨x, hx⟩).1 ∈ ψ.dom.1 := fun x => by
    simp only [D, Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, ha, hfa, hax⟩ => ⟨hax ▸ ha, by subst hax; exact hfa⟩,
      fun ⟨hx, hfx⟩ => ⟨x, hx, hfx, rfl⟩⟩
  have hR_iff : ∀ z : C, z ∈ R ↔ ∃ hz : z ∈ ψ.rng.1, (ψ.equiv.symm ⟨z, hz⟩).1 ∈ φ.rng.1 := fun z => by
    simp only [R, Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨c, hc, hfc, hcz⟩ => ⟨hcz ▸ hc, by subst hcz; exact hfc⟩,
      fun ⟨hz, hfz⟩ => ⟨z, hz, hfz, rfl⟩⟩
  { dom := ⟨D, hD⟩
    rng := ⟨R, hR⟩
    equiv :=
      { toFun := fun ⟨x, hx⟩ =>
          have h := (hD_iff x).mp hx
          ⟨(ψ.equiv ⟨(φ.equiv ⟨x, h.1⟩).1, h.2⟩).1, (hR_iff _).mpr ⟨(ψ.equiv _).2, by simp⟩⟩
        invFun := fun ⟨z, hz⟩ =>
          have h := (hR_iff z).mp hz
          ⟨(φ.equiv.symm ⟨(ψ.equiv.symm ⟨z, h.1⟩).1, h.2⟩).1, (hD_iff _).mpr ⟨(φ.equiv.symm _).2, by simp⟩⟩
        left_inv := fun ⟨x, hx⟩ => by ext; simp
        right_inv := fun ⟨z, hz⟩ => by ext; simp
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have h1 : Continuous (fun x : D => (⟨x.1, ((hD_iff x.1).mp x.2).1⟩ : φ.dom.1)) :=
            Continuous.subtype_mk continuous_subtypeVal _
          have h2 : Continuous (fun x : D => (⟨(φ.equiv ⟨x.1, ((hD_iff x.1).mp x.2).1⟩).1, ((hD_iff x.1).mp x.2).2⟩ : ψ.dom.1)) :=
            Continuous.subtype_mk (continuous_subtypeVal.comp (φ.equiv.continuous.comp h1)) _
          exact continuous_subtypeVal.comp (ψ.equiv.continuous.comp h2)
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          have h1 : Continuous (fun z : R => (⟨z.1, ((hR_iff z.1).mp z.2).1⟩ : ψ.rng.1)) :=
            Continuous.subtype_mk continuous_subtypeVal _
          have h2 : Continuous (fun z : R => (⟨(ψ.equiv.symm ⟨z.1, ((hR_iff z.1).mp z.2).1⟩).1, ((hR_iff z.1).mp z.2).2⟩ : φ.rng.1)) :=
            Continuous.subtype_mk (continuous_subtypeVal.comp (ψ.equiv.symm.continuous.comp h1)) _
          exact continuous_subtypeVal.comp (φ.equiv.symm.continuous.comp h2) } }

theorem ClopenPartialMap.mem_trans_dom {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (φ : ClopenPartialMap A B) (ψ : ClopenPartialMap B C) (x : A) :
    x ∈ (φ.trans ψ).dom.1 ↔ ∃ hx : x ∈ φ.dom.1, (φ.equiv ⟨x, hx⟩).1 ∈ ψ.dom.1 := by
  simp only [ClopenPartialMap.trans, Set.mem_image, Set.mem_preimage, Subtype.exists]
  exact ⟨fun ⟨a, ha, hfa, hax⟩ => ⟨hax ▸ ha, by subst hax; exact hfa⟩,
    fun ⟨hx, hfx⟩ => ⟨x, hx, hfx, rfl⟩⟩

theorem ClopenPartialMap.trans_apply {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (φ : ClopenPartialMap A B) (ψ : ClopenPartialMap B C)
    {x : A} (hx : x ∈ (φ.trans ψ).dom.1) :
    ((φ.trans ψ).equiv ⟨x, hx⟩).1 =
      (ψ.equiv ⟨(φ.equiv ⟨x, ((φ.mem_trans_dom ψ x).mp hx).1⟩).1, ((φ.mem_trans_dom ψ x).mp hx).2⟩).1 := rfl

/-- Single-letter step map from a family of `NamedMatching`s. -/
def stepMap {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X) (ℓ : ι × Bool) :
    ClopenPartialMap X X :=
  if ℓ.2 = false then ⟨(M ℓ.1).dom, (M ℓ.1).rng, (M ℓ.1).equiv⟩
  else ⟨(M ℓ.1).rng, (M ℓ.1).dom, (M ℓ.1).equiv.symm⟩

/-- Inverse of a directed letter. -/
def invLetter {ι : Type*} (ℓ : ι × Bool) : ι × Bool := (ℓ.1, !ℓ.2)

/-- Inverse of a word (reverse and invert every letter). -/
def invWord {ι : Type*} (w : List (ι × Bool)) : List (ι × Bool) :=
  (w.map invLetter).reverse

/-- Reduced word: no letter is immediately followed by its inverse. -/
def IsReduced {ι : Type*} : List (ι × Bool) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ invLetter a ∧ IsReduced (b :: rest)

/-- Partial homeomorphism evaluated along a word `w` (left-to-right). -/
def wordMap {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X) :
    List (ι × Bool) → ClopenPartialMap X X
  | [] => ClopenPartialMap.refl X
  | ℓ :: rest => (stepMap M ℓ).trans (wordMap M rest)

/-- A family `M` of named clopen matchings forms a forest (counting parallel edges as length-2
cycles) iff no nonempty reduced word has a fixed point. -/
def IsForestFamily {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X) : Prop :=
  ∀ (w : List (ι × Bool)), w ≠ [] → IsReduced w →
    ∀ (x : X) (hx : x ∈ (wordMap M w).dom.1), ((wordMap M w).equiv ⟨x, hx⟩).1 ≠ x

theorem wordMap_append_dom {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    (w₁ w₂ : List (ι × Bool)) (x : X) :
    x ∈ (wordMap M (w₁ ++ w₂)).dom.1 ↔
      ∃ hx : x ∈ (wordMap M w₁).dom.1, ((wordMap M w₁).equiv ⟨x, hx⟩).1 ∈ (wordMap M w₂).dom.1 := by
  induction w₁ generalizing x with
  | nil => simp [wordMap, ClopenPartialMap.refl]; exact Iff.rfl
  | cons ℓ rest ih =>
    simp only [List.cons_append, wordMap, ClopenPartialMap.mem_trans_dom]
    constructor
    · rintro ⟨hx, hrest⟩
      obtain ⟨hr1, hr2⟩ := (ih _).mp hrest
      exact ⟨⟨hx, hr1⟩, hr2⟩
    · rintro ⟨⟨hx, hr1⟩, hr2⟩
      exact ⟨hx, (ih _).mpr ⟨hr1, hr2⟩⟩

theorem wordMap_append_apply {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    (w₁ w₂ : List (ι × Bool)) {x : X} (hx : x ∈ (wordMap M (w₁ ++ w₂)).dom.1) :
    ((wordMap M (w₁ ++ w₂)).equiv ⟨x, hx⟩).1 =
      ((wordMap M w₂).equiv ⟨((wordMap M w₁).equiv ⟨x, ((wordMap_append_dom M w₁ w₂ x).mp hx).1⟩).1,
        ((wordMap_append_dom M w₁ w₂ x).mp hx).2⟩).1 := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons ℓ rest ih =>
    exact ih (x := ((stepMap M ℓ).equiv ⟨x, ((ClopenPartialMap.mem_trans_dom _ _ _).mp hx).1⟩).1)
      ((ClopenPartialMap.mem_trans_dom _ _ _).mp hx).2

theorem stepMap_inv_dom {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    (ℓ : ι × Bool) : (stepMap M (invLetter ℓ)).dom = (stepMap M ℓ).rng := by
  rcases ℓ with ⟨i, b⟩; cases b <;> rfl

theorem stepMap_inv_apply {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    (ℓ : ι × Bool) {x : X} (hx : x ∈ (stepMap M ℓ).dom.1) :
    ∃ hy : ((stepMap M ℓ).equiv ⟨x, hx⟩).1 ∈ (stepMap M (invLetter ℓ)).dom.1,
      ((stepMap M (invLetter ℓ)).equiv ⟨_, hy⟩).1 = x := by
  rcases ℓ with ⟨i, b⟩
  cases b with
  | false =>
    refine ⟨((M i).equiv ⟨x, hx⟩).2, ?_⟩
    exact congrArg Subtype.val ((M i).equiv.left_inv ⟨x, hx⟩)
  | true =>
    refine ⟨((M i).equiv.symm ⟨x, hx⟩).2, ?_⟩
    exact congrArg Subtype.val ((M i).equiv.right_inv ⟨x, hx⟩)

theorem wordMap_invWord {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    (w : List (ι × Bool)) {x : X} (hx : x ∈ (wordMap M w).dom.1) :
    ∃ hy : ((wordMap M w).equiv ⟨x, hx⟩).1 ∈ (wordMap M (invWord w)).dom.1,
      ((wordMap M (invWord w)).equiv ⟨_, hy⟩).1 = x := by
  induction w generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons ℓ rest ih =>
    have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ) (wordMap M rest) x).mp hx
    obtain ⟨hy, hback⟩ := ih h1.2
    obtain ⟨hz, hback1⟩ := stepMap_inv_apply M ℓ h1.1
    have hinv : invWord (ℓ :: rest) = invWord rest ++ [invLetter ℓ] := by simp [invWord]
    have hdom_sing : ((stepMap M ℓ).equiv ⟨x, h1.1⟩).1 ∈ (wordMap M [invLetter ℓ]).dom.1 :=
      (ClopenPartialMap.mem_trans_dom _ _ _).mpr ⟨hz, trivial⟩
    have hmem : ((wordMap M (ℓ :: rest)).equiv ⟨x, hx⟩).1 ∈ (wordMap M (invWord (ℓ :: rest))).dom.1 := by
      rw [hinv, wordMap_append_dom]
      refine ⟨hy, ?_⟩
      change ((wordMap M (invWord rest)).equiv ⟨_, hy⟩).1 ∈ _
      rw [hback]; exact hdom_sing
    refine ⟨hmem, ?_⟩
    have hval : ((wordMap M (invWord rest ++ [invLetter ℓ])).equiv ⟨_, hinv ▸ hmem⟩).1 = x := by
      rw [wordMap_append_apply]
      have hmid : ((wordMap M (invWord rest)).equiv ⟨_, _⟩).1 = ((stepMap M ℓ).equiv ⟨x, h1.1⟩).1 := hback
      have harg : (⟨((wordMap M (invWord rest)).equiv ⟨((wordMap M (ℓ :: rest)).equiv ⟨x, hx⟩).1,
            ((wordMap_append_dom M (invWord rest) [invLetter ℓ] _).mp (hinv ▸ hmem)).1⟩).1,
            ((ClopenPartialMap.mem_trans_dom (stepMap M (invLetter ℓ)) (ClopenPartialMap.refl X) _).mp
              ((wordMap_append_dom M (invWord rest) [invLetter ℓ] _).mp (hinv ▸ hmem)).2).1⟩ :
            (stepMap M (invLetter ℓ)).dom.1) = ⟨((stepMap M ℓ).equiv ⟨x, h1.1⟩).1, hz⟩ := Subtype.ext hmid
      change ((stepMap M (invLetter ℓ)).equiv _).1 = x
      rw [harg]; exact hback1
    have hcast : ∀ (u : List (ι × Bool)) (hu : u = invWord (ℓ :: rest)) (hmem' : ((wordMap M (ℓ :: rest)).equiv ⟨x, hx⟩).1 ∈ (wordMap M u).dom.1),
        ((wordMap M u).equiv ⟨_, hmem'⟩).1 = ((wordMap M (invWord (ℓ :: rest))).equiv ⟨_, hmem⟩).1 := by
      rintro _ rfl _; rfl
    exact (hcast _ hinv.symm _).symm.trans hval

theorem isReduced_invWord {ι : Type*} {w : List (ι × Bool)} (h : IsReduced w) :
    IsReduced (invWord w) := by
  have happ : ∀ (u : List (ι × Bool)) (a : ι × Bool), IsReduced u →
      (∀ b, u.getLast? = some b → a ≠ invLetter b) → IsReduced (u ++ [a]) := by
    intro u a hu hlast
    induction u with
    | nil => trivial
    | cons x rest ih =>
      cases rest with
      | nil =>
        refine ⟨hlast x rfl, trivial⟩
      | cons y rest' =>
        exact ⟨hu.1, ih hu.2 (by simpa using hlast)⟩
  induction w with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' =>
      have hEq : invWord (a :: b :: rest') = invWord (b :: rest') ++ [invLetter a] := by
        simp only [invWord, List.reverse_cons, List.map_cons]
      rw [hEq]
      apply happ _ _ (ih h.2)
      intro c hc
      have hlast : (invWord (b :: rest')).getLast? = some (invLetter b) := by
        simp only [invWord, List.reverse_cons, List.map_cons, List.getLast?_concat]
      rw [hlast] at hc
      have hcb : c = invLetter b := (Option.some.inj hc).symm
      subst hcb
      intro heq
      apply h.1
      rcases a with ⟨ia, ba⟩; rcases b with ⟨ib, bb⟩
      simp only [invLetter, Prod.mk.injEq] at heq ⊢
      exact ⟨heq.1.symm, by cases ba <;> cases bb <;> simp at heq ⊢⟩

theorem isReduced_append_of_ne {ι : Type*} {u v : List (ι × Bool)}
    (hu : IsReduced u) (hv : IsReduced v)
    (hjoin : ∀ a b, u.getLast? = some a → v.head? = some b → b ≠ invLetter a) :
    IsReduced (u ++ v) := by
  induction u with
  | nil => simpa using hv
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => trivial
      | cons b rest' => exact ⟨hjoin a b rfl rfl, hv⟩
    | cons c rest' =>
      exact ⟨hu.1, ih hu.2 (by simpa using hjoin)⟩

theorem isReduced_drop {ι : Type*} {w : List (ι × Bool)} (h : IsReduced w) (k : ℕ) :
    IsReduced (w.drop k) := by
  induction k generalizing w with
  | zero => simpa using h
  | succ k ih =>
    cases w with
    | nil => trivial
    | cons a rest =>
      cases rest with
      | nil => simp [IsReduced]
      | cons b rest' => exact ih h.2

theorem isReduced_take {ι : Type*} {w : List (ι × Bool)} (h : IsReduced w) (k : ℕ) :
    IsReduced (w.take k) := by
  induction k generalizing w with
  | zero => trivial
  | succ k ih =>
    cases w with
    | nil => trivial
    | cons a rest =>
      cases k with
      | zero => trivial
      | succ k' =>
        cases rest with
        | nil => trivial
        | cons b rest' => exact ⟨h.1, ih h.2⟩

/-- Extend a family `M : ι → NamedMatching X` by adding a new matching `f : A ≃ₜ B` at `none`. -/
def extendM {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1) (f : A.1 ≃ₜ B.1) :
    Option ι → NamedMatching X
  | none => ⟨A, B, hAB, f⟩
  | some i => M i

/-- Delete the cell `U ⊆ A` (and its image `f '' U ⊆ B`) from the `none` matching of `extendM`. -/
def deleteCellM {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1) (f : A.1 ≃ₜ B.1)
    (U : {S : Set A.1 // IsClopen S}) : Option ι → NamedMatching X
  | some i => M i
  | none =>
    let A' : Set X := Subtype.val '' (U.1ᶜ)
    let B' : Set X := Subtype.val '' ((f '' U.1)ᶜ)
    have hA' : IsClopen A' :=
      ⟨A.2.isClosed.isClosedMap_subtypeVal _ U.2.compl.isClosed,
       A.2.isOpen.isOpenMap_subtypeVal _ U.2.compl.isOpen⟩
    have hfU : IsClopen (f '' U.1) := ⟨f.isClosedMap _ U.2.isClosed, f.isOpenMap _ U.2.isOpen⟩
    have hB' : IsClopen B' :=
      ⟨B.2.isClosed.isClosedMap_subtypeVal _ hfU.compl.isClosed,
       B.2.isOpen.isOpenMap_subtypeVal _ hfU.compl.isOpen⟩
    have hdisj : Disjoint A' B' :=
      hAB.mono (by rintro _ ⟨a, _, rfl⟩; exact a.2) (by rintro _ ⟨b, _, rfl⟩; exact b.2)
    { dom := ⟨A', hA'⟩
      rng := ⟨B', hB'⟩
      disj := hdisj
      equiv :=
        { toFun := fun ⟨x, hx⟩ =>
            have hxa : x ∈ A.1 := by rcases hx with ⟨a, _, rfl⟩; exact a.2
            have hxnot : (⟨x, hxa⟩ : A.1) ∉ U.1 := by rcases hx with ⟨a, ha, rfl⟩; exact ha
            ⟨(f ⟨x, hxa⟩).1, ⟨f ⟨x, hxa⟩, fun ⟨a, haU, hfa⟩ => hxnot (f.injective hfa ▸ haU), rfl⟩⟩
          invFun := fun ⟨y, hy⟩ =>
            have hyb : y ∈ B.1 := by rcases hy with ⟨b, _, rfl⟩; exact b.2
            have hynot : (⟨y, hyb⟩ : B.1) ∉ f '' U.1 := by rcases hy with ⟨b, hb, rfl⟩; exact hb
            ⟨(f.symm ⟨y, hyb⟩).1, ⟨f.symm ⟨y, hyb⟩, fun hU => hynot ⟨_, hU, f.apply_symm_apply _⟩, rfl⟩⟩
          left_inv := fun ⟨x, hx⟩ => by ext; simp
          right_inv := fun ⟨y, hy⟩ => by ext; simp
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have h1 : Continuous (fun x : A' => (⟨x.1, by rcases x.2 with ⟨a, _, ha⟩; rw [← ha]; exact a.2⟩ : A.1)) :=
              Continuous.subtype_mk continuous_subtypeVal _
            exact continuous_subtypeVal.comp (f.continuous.comp h1)
          continuous_invFun := by
            refine Continuous.subtype_mk ?_ _
            have h1 : Continuous (fun y : B' => (⟨y.1, by rcases y.2 with ⟨b, _, hb⟩; rw [← hb]; exact b.2⟩ : B.1)) :=
              Continuous.subtype_mk continuous_subtypeVal _
            exact continuous_subtypeVal.comp (f.symm.continuous.comp h1) } }

end BaireCompletion
end Paper3
