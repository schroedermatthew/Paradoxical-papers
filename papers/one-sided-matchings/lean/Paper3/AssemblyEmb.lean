import Paper3.Basic
import Paper3.Loads
import Paper3.TreeSpace
import Paper3.PartialForests
import Paper3.MinimalCenter
import Paper3.BaireCompletion
import Paper3.Charges
import Paper3.AssemblyBase

/-!
# Paper 3, §7: Joining the four forests

Formalizes **Section 7** of Paper 3:
1. `ClopenEmb` utilities for open-and-closed summand embeddings and `NamedMatching` builders.
2. Forest-family proofs for `TreeSpec` and the central `Q₀ ↔ Q₁` minimal forest.
3. Concrete vertex space `AssembledV` (10 summands: `T₀, T₁, U₀, U₁, R₁, R₀, J₀, J₁, Q₀, Q₁`),
   terminal color/deficit decomposition, and global filling vector charge `μV`.
4. Base forest `M₀` (old edges + terminal-to-`R` leaves + central `id, L_Q`) and `IsForestFamily M₀`.
5. Adding all §7.1 new matchings (`rj0`, `rj1`, `qExtra`, `beta`, `gamma`, `alpha`) via
   `lemmaB1_add_many`, with point-mass subtraction at `x_z^* ∈ J₀(c_*, z)`.
6. §7.2 palette permutation `π_c = Equiv.swap 1 c`, piece coloring, `IsForest`, and `Regular d`.
7. §7.3 `Minimal` and `¬ HasInvariantProb`, plus the §8.2 double-counting identity
   `k • oneVec = ∑ z, ℓ(x_z^*, c_*) • bVec z`, exported in `AssembledForest`.
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.MinimalCenter
open Paper3.BaireCompletion Paper3.Charges

namespace Paper3
namespace Assembly

/-! ### 1. Clopen embeddings and matching constructors -/

/-- An injective continuous open-and-closed map `A → B`. -/
structure ClopenEmb (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] where
  toFun : A → B
  inj : Function.Injective toFun
  cont : Continuous toFun
  openMap : IsOpenMap toFun
  closedMap : IsClosedMap toFun

namespace ClopenEmb

def id (A : Type*) [TopologicalSpace A] : ClopenEmb A A where
  toFun := _root_.id
  inj := Function.injective_id
  cont := continuous_id
  openMap := IsOpenMap.id
  closedMap := IsClosedMap.id

def comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (g : ClopenEmb B C) (f : ClopenEmb A B) : ClopenEmb A C where
  toFun := g.toFun ∘ f.toFun
  inj := g.inj.comp f.inj
  cont := g.cont.comp f.cont
  openMap := g.openMap.comp f.openMap
  closedMap := g.closedMap.comp f.closedMap

def inl (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] : ClopenEmb A (A ⊕ B) where
  toFun := Sum.inl
  inj := Sum.inl_injective
  cont := continuous_inl
  openMap := IsOpenEmbedding.isOpenMap .inl
  closedMap := IsClosedEmbedding.isClosedMap .inl

def inr (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] : ClopenEmb B (A ⊕ B) where
  toFun := Sum.inr
  inj := Sum.inr_injective
  cont := continuous_inr
  openMap := IsOpenEmbedding.isOpenMap .inr
  closedMap := IsClosedEmbedding.isClosedMap .inr

def subtype {A : Type*} [TopologicalSpace A] (S : Set A) (hS : IsClopen S) : ClopenEmb S A where
  toFun := Subtype.val
  inj := Subtype.val_injective
  cont := continuous_subtypeVal
  openMap := hS.isOpen.isOpenMap_subtypeVal
  closedMap := hS.isClosed.isClosedMap_subtypeVal

def sum {A₁ A₂ B : Type*} [TopologicalSpace A₁] [TopologicalSpace A₂] [TopologicalSpace B]
    (e₁ : ClopenEmb A₁ B) (e₂ : ClopenEmb A₂ B)
    (hdisj : Disjoint (Set.range e₁.toFun) (Set.range e₂.toFun)) : ClopenEmb (A₁ ⊕ A₂) B where
  toFun := Sum.elim e₁.toFun e₂.toFun
  inj := fun x y h => by
    cases x <;> cases y
    · exact congrArg Sum.inl (e₁.inj h)
    · exact (Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, h.symm⟩).elim
    · exact (Set.disjoint_left.mp hdisj ⟨_, h.symm⟩ ⟨_, rfl⟩).elim
    · exact congrArg Sum.inr (e₂.inj h)
  cont := e₁.cont.sumElim e₂.cont
  openMap := fun U hU => by
    have hEq : Sum.elim e₁.toFun e₂.toFun '' U =
        (e₁.toFun '' (Sum.inl ⁻¹' U)) ∪ (e₂.toFun '' (Sum.inr ⁻¹' U)) := by
      ext b; simp only [Set.mem_image, Set.mem_union, Set.mem_preimage]
      constructor
      · rintro ⟨a | a, ha, rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨Sum.inl a, ha, rfl⟩
        · exact ⟨Sum.inr a, ha, rfl⟩
    rw [hEq]
    exact (e₁.openMap _ (isOpen_sum_iff.mp hU).1).union (e₂.openMap _ (isOpen_sum_iff.mp hU).2)
  closedMap := fun U hU => by
    have hEq : Sum.elim e₁.toFun e₂.toFun '' U =
        (e₁.toFun '' (Sum.inl ⁻¹' U)) ∪ (e₂.toFun '' (Sum.inr ⁻¹' U)) := by
      ext b; simp only [Set.mem_image, Set.mem_union, Set.mem_preimage]
      constructor
      · rintro ⟨a | a, ha, rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨Sum.inl a, ha, rfl⟩
        · exact ⟨Sum.inr a, ha, rfl⟩
    rw [hEq]
    exact (e₁.closedMap _ (isClosed_sum_iff.mp hU).1).union (e₂.closedMap _ (isClosed_sum_iff.mp hU).2)

def imageClopen {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : ClopenEmb A B) (U : {S : Set A // IsClopen S}) : {S : Set B // IsClopen S} :=
  ⟨e.toFun '' U.1, ⟨e.closedMap _ U.2.isClosed, e.openMap _ U.2.isOpen⟩⟩

def rangeClopen {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : ClopenEmb A B) : {S : Set B // IsClopen S} :=
  ⟨Set.range e.toFun, by
    rw [← Set.image_univ]; exact ⟨e.closedMap _ isClosed_univ, e.openMap _ isOpen_univ⟩⟩

def homeoImage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : ClopenEmb A B) (U : {S : Set A // IsClopen S}) : U.1 ≃ₜ (e.imageClopen U).1 :=
  let toF : U.1 → (e.imageClopen U).1 := fun x => ⟨e.toFun x.1, ⟨x.1, x.2, rfl⟩⟩
  have hbij : Function.Bijective toF :=
    ⟨fun x y h => Subtype.ext (e.inj (congrArg Subtype.val h)),
     fun ⟨_, x, hx, hEq⟩ => ⟨⟨x, hx⟩, Subtype.ext hEq⟩⟩
  have hcont : Continuous toF := Continuous.subtype_mk (e.cont.comp continuous_subtypeVal) _
  have hopen : IsOpenMap toF := fun V hV => by
    obtain ⟨W, hWopen, rfl⟩ := isOpen_induced_iff.mp hV
    have hEq : toF '' (Subtype.val ⁻¹' W : Set U.1) =
        Subtype.val ⁻¹' (e.toFun '' (W ∩ U.1)) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists, toF]
      constructor
      · rintro ⟨a, haU, haW, hEq⟩
        exact ⟨a, ⟨haW, haU⟩, congrArg Subtype.val hEq⟩
      · rintro ⟨a, ⟨haW, haU⟩, hEq⟩
        exact ⟨a, haU, haW, Subtype.ext hEq⟩
    rw [hEq]
    exact (e.openMap _ (hWopen.inter U.2.isOpen)).preimage continuous_subtypeVal
  let eqv := Equiv.ofBijective toF hbij
  { toEquiv := eqv
    continuous_toFun := hcont
    continuous_invFun := continuous_def.mpr fun V hV => by
      have hpre : eqv.invFun ⁻¹' V = toF '' V := by
        ext y; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hy => ⟨eqv.invFun y, hy, eqv.right_inv y⟩,
               fun ⟨a, ha, hEq⟩ => by rw [← hEq]; simpa [eqv] using ha⟩
      rw [hpre]; exact hopen V hV }

/-- Build a `NamedMatching B` from two `ClopenEmb`s into `B` and a homeomorphism `f : U ≃ₜ V`. -/
def matching {A C B : Type*} [TopologicalSpace A] [TopologicalSpace C] [TopologicalSpace B]
    (e₁ : ClopenEmb A B) (e₂ : ClopenEmb C B)
    (U : {S : Set A // IsClopen S}) (V : {S : Set C // IsClopen S})
    (hdisj : Disjoint (e₁.imageClopen U).1 (e₂.imageClopen V).1)
    (f : U.1 ≃ₜ V.1) : NamedMatching B where
  dom := e₁.imageClopen U
  rng := e₂.imageClopen V
  disj := hdisj
  equiv := (e₁.homeoImage U).symm.trans (f.trans (e₂.homeoImage V))

theorem matching_apply {A C B : Type*} [TopologicalSpace A] [TopologicalSpace C] [TopologicalSpace B]
    (e₁ : ClopenEmb A B) (e₂ : ClopenEmb C B)
    (U : {S : Set A // IsClopen S}) (V : {S : Set C // IsClopen S})
    (hdisj : Disjoint (e₁.imageClopen U).1 (e₂.imageClopen V).1)
    (f : U.1 ≃ₜ V.1) (x : U.1) (hx : e₁.toFun x.1 ∈ (e₁.imageClopen U).1) :
    ((matching e₁ e₂ U V hdisj f).equiv ⟨e₁.toFun x.1, hx⟩).1 = e₂.toFun (f x).1 := by
  change e₂.toFun (f ((e₁.homeoImage U).symm ⟨e₁.toFun x.1, hx⟩)).1 = e₂.toFun (f x).1
  have h1 : (e₁.homeoImage U).symm ⟨e₁.toFun x.1, hx⟩ = x := (e₁.homeoImage U).left_inv x
  rw [h1]

theorem matching_symm_apply {A C B : Type*} [TopologicalSpace A] [TopologicalSpace C] [TopologicalSpace B]
    (e₁ : ClopenEmb A B) (e₂ : ClopenEmb C B)
    (U : {S : Set A // IsClopen S}) (V : {S : Set C // IsClopen S})
    (hdisj : Disjoint (e₁.imageClopen U).1 (e₂.imageClopen V).1)
    (f : U.1 ≃ₜ V.1) (y : V.1) (hy : e₂.toFun y.1 ∈ (e₂.imageClopen V).1) :
    ((matching e₁ e₂ U V hdisj f).equiv.symm ⟨e₂.toFun y.1, hy⟩).1 = e₁.toFun (f.symm y).1 := by
  change e₁.toFun (f.symm ((e₂.homeoImage V).symm ⟨e₂.toFun y.1, hy⟩)).1 = e₁.toFun (f.symm y).1
  have h1 : (e₂.homeoImage V).symm ⟨e₂.toFun y.1, hy⟩ = y := (e₂.homeoImage V).left_inv y
  rw [h1]

/-- Build a `NamedMatching B` for one color `c` of a `ColorGraph A I` embedded by `e : ClopenEmb A B`. -/
def matchingOfColor {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : ClopenEmb A B) (G : ColorGraph A I) (c : I) : NamedMatching B :=
  let U : {S : Set A // IsClopen S} := ⟨G.active c ∩ G.sideSet false, (G.active_clopen c).inter (G.isClopen_sideSet false)⟩
  let V : {S : Set A // IsClopen S} := ⟨G.active c ∩ G.sideSet true, (G.active_clopen c).inter (G.isClopen_sideSet true)⟩
  have hdisj : Disjoint (e.imageClopen U).1 (e.imageClopen V).1 :=
    Set.disjoint_image_of_injective e.inj ((G.sideSet_disjoint false).mono Set.inter_subset_right Set.inter_subset_right)
  let f : U.1 ≃ₜ V.1 :=
    { toFun := fun x => ⟨G.turn c x.1, G.stays c x.1 x.2.1,
        by change G.side (G.turn c x.1) = true; rw [G.changes c x.1 x.2.1, show G.side x.1 = false from x.2.2]; rfl⟩
      invFun := fun y => ⟨G.turn c y.1, G.stays c y.1 y.2.1,
        by change G.side (G.turn c y.1) = false; rw [G.changes c y.1 y.2.1, show G.side y.1 = true from y.2.2]; rfl⟩
      left_inv := fun x => Subtype.ext (G.invol c x.1)
      right_inv := fun y => Subtype.ext (G.invol c y.1)
      continuous_toFun := Continuous.subtype_mk ((G.turn c).continuous.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk ((G.turn c).continuous.comp continuous_subtypeVal) _ }
  matching e e U V hdisj f

theorem matchingOfColor_apply {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : ClopenEmb A B) (G : ColorGraph A I) (c : I) (x : A)
    (hx : x ∈ G.active c ∧ G.side x = false)
    (hx' : e.toFun x ∈ (matchingOfColor e G c).dom.1) :
    ((matchingOfColor e G c).equiv ⟨e.toFun x, hx'⟩).1 = e.toFun (G.turn c x) :=
  matching_apply e e ⟨G.active c ∩ G.sideSet false, (G.active_clopen c).inter (G.isClopen_sideSet false)⟩
    ⟨G.active c ∩ G.sideSet true, (G.active_clopen c).inter (G.isClopen_sideSet true)⟩ _ _ ⟨x, hx⟩ hx'

theorem matchingOfColor_symm_apply {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : ClopenEmb A B) (G : ColorGraph A I) (c : I) (y : A)
    (hy : y ∈ G.active c ∧ G.side y = true)
    (hy' : e.toFun y ∈ (matchingOfColor e G c).rng.1) :
    ((matchingOfColor e G c).equiv.symm ⟨e.toFun y, hy'⟩).1 = e.toFun (G.turn c y) :=
  matching_symm_apply e e ⟨G.active c ∩ G.sideSet false, (G.active_clopen c).inter (G.isClopen_sideSet false)⟩
    ⟨G.active c ∩ G.sideSet true, (G.active_clopen c).inter (G.isClopen_sideSet true)⟩ _ _ ⟨y, hy⟩ hy'

end ClopenEmb

end Assembly
end Paper3
