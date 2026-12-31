import Paper3.WordsCrossing

/-!
# Paper 3, §8.4: Tagged clopen word equivalence (`TaggedClopen`, `TaggedEquiv`, `TaggedEmbed`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Words

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly Theorem1

section WordEquiv

variable {V I : Type*} [TopologicalSpace V]

/-! ### 4. Tagged clopen word equivalence (`≃`, `⪯`) and proper infiniteness cancellation (§8.4) -/

/-- A tagged clopen object: a finite index type `α` and a family of clopen sets `S : α → Set V`. -/
structure TaggedClopen (V : Type*) [TopologicalSpace V] where
  Idx : Type
  [fin : Fintype Idx]
  set : Idx → Set V
  clopen : ∀ i, IsClopen (set i)

attribute [instance] TaggedClopen.fin

/-- Point type of a `TaggedClopen`: `Σ i, A.set i`. -/
abbrev TaggedClopen.Pt {V : Type*} [TopologicalSpace V] (A : TaggedClopen V) := Σ i : A.Idx, A.set i

theorem pt_ext {V : Type*} [TopologicalSpace V] {A : TaggedClopen V}
    {p q : A.Pt} (hi : p.1 = q.1) (hx : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨i, x, hxA⟩; rcases q with ⟨j, y, hyA⟩
  dsimp only at hi hx; subst hi; subst hx; rfl

/-- Disjoint tagged union `A + B` (§8.4). -/
def TaggedClopen.add (A B : TaggedClopen V) : TaggedClopen V where
  Idx := A.Idx ⊕ B.Idx
  set := Sum.elim A.set B.set
  clopen := fun i => by cases i; exact A.clopen _; exact B.clopen _

/-- Single untagged clopen set as a `TaggedClopen`. -/
def TaggedClopen.single (U : Set V) (hU : IsClopen U) : TaggedClopen V where
  Idx := Unit
  set := fun _ => U
  clopen := fun _ => hU

/-- `k` tagged copies of a clopen set `U`: `k U`. -/
def TaggedClopen.copies (k : ℕ) (U : Set V) (hU : IsClopen U) : TaggedClopen V where
  Idx := Fin k
  set := fun _ => U
  clopen := fun _ => hU

/-- Clopen word equivalence `A ≃ B` between two `TaggedClopen`s on `G` (§8.4). -/
structure TaggedEquiv (G : ColorGraph V I) (A B : TaggedClopen V) where
  word : A.Pt → List I
  tgtIdx : A.Pt → B.Idx
  word_lc : ∀ i : A.Idx, IsLocallyConstant (fun x : A.set i => word ⟨i, x⟩)
  tgtIdx_lc : ∀ i : A.Idx, IsLocallyConstant (fun x : A.set i => tgtIdx ⟨i, x⟩)
  valid : ∀ p : A.Pt, colorWalkValid G (word p) p.2.1
  mem_tgt : ∀ p : A.Pt, colorWalkEnd G (word p) p.2.1 ∈ B.set (tgtIdx p)
  bij : Function.Bijective (fun p : A.Pt => (⟨tgtIdx p, ⟨colorWalkEnd G (word p) p.2.1, mem_tgt p⟩⟩ : B.Pt))

/-- Clopen word embedding `A ⪯ B` (equivalent to a clopen sub-object of `B`, with clopen complement `D`,
so `B ≃ A + D`) (§8.4)! -/
def TaggedEmbed (G : ColorGraph V I) (A B : TaggedClopen V) : Prop :=
  ∃ D : TaggedClopen V, Nonempty (TaggedEquiv G (A.add D) B)

/-- Reflexivity `A ≃ A`. -/
def TaggedEquiv.refl (G : ColorGraph V I) (A : TaggedClopen V) : TaggedEquiv G A A where
  word := fun _ => []
  tgtIdx := fun p => p.1
  word_lc := fun _ => .const []
  tgtIdx_lc := fun i => .const i
  valid := fun _ => trivial
  mem_tgt := fun p => p.2.2
  bij := ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h => by
    dsimp only at h
    have hi : i₁ = i₂ := congrArg Sigma.fst h
    subst hi
    have hx : x₁ = x₂ := eq_of_heq (Sigma.ext_iff.mp h).2
    rw [hx],
    fun p => ⟨p, rfl⟩⟩

/-- Symmetry `A ≃ B → B ≃ A`. -/
def TaggedEquiv.symm {G : ColorGraph V I} {A B : TaggedClopen V} (e : TaggedEquiv G A B) :
    TaggedEquiv G B A := by
  let toF : A.Pt ≃ B.Pt := Equiv.ofBijective _ e.bij
  -- Show `toF` is a homeomorphism on each piece, so `toF.symm` has locally constant `(word.reverse, srcIdx)`!
  have hcont_inv : ∀ j : B.Idx, IsLocallyConstant (fun y : B.set j => ((e.word (toF.symm ⟨j, y⟩)).reverse, (toF.symm ⟨j, y⟩).1)) := by
    intro j
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    let p := toF.symm ⟨j, y⟩
    have hp : toF p = ⟨j, y⟩ := toF.apply_symm_apply _
    have hlc_p := ((e.word_lc p.1).prodMk (e.tgtIdx_lc p.1))
    have hev := (IsLocallyConstant.iff_eventually_eq _).mp hlc_p p.2
    obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hev
    -- Image of `U` under `colorWalkEnd G (e.word p)` is open in `B.set j` and contains `y`!
    let V0 : Set V := colorWalkEnd G (e.word p) '' (Subtype.val '' U)
    have hV0_open : IsOpen V0 :=
      (colorWalkEnd_homeo G (e.word p)).isOpenMap _ ((A.clopen p.1).isOpen.isOpenMap_subtypeVal _ hUopen)
    have hyV0 : y.1 ∈ V0 := ⟨p.2.1, ⟨p.2, hpU, rfl⟩, congrArg (fun z : B.Pt => z.2.1) hp⟩
    filter_upwards [(hV0_open.preimage continuous_subtypeVal).mem_nhds hyV0] with y' ⟨x', ⟨x'sub, hx'U, hx'Eq⟩, hx'End⟩
    subst hx'Eq
    have hEq := hUsub hx'U
    have hwEq : e.word ⟨p.1, x'sub⟩ = e.word p := congrArg Prod.fst hEq
    have hjEq : e.tgtIdx ⟨p.1, x'sub⟩ = e.tgtIdx p := congrArg Prod.snd hEq
    have hjEq' : e.tgtIdx ⟨p.1, x'sub⟩ = j := hjEq.trans (congrArg Sigma.fst hp)
    have htoF : toF ⟨p.1, x'sub⟩ = ⟨j, y'⟩ :=
      pt_ext hjEq' (by change colorWalkEnd G (e.word ⟨p.1, x'sub⟩) x'sub.1 = y'.1; rw [hwEq]; exact hx'End)
    have hsymm : toF.symm ⟨j, y'⟩ = ⟨p.1, x'sub⟩ := toF.injective (by rw [toF.apply_symm_apply, htoF])
    rw [hsymm, hwEq]
  refine
    { word := fun q => (e.word (toF.symm q)).reverse
      tgtIdx := fun q => (toF.symm q).1
      word_lc := fun j => (hcont_inv j).comp Prod.fst
      tgtIdx_lc := fun j => (hcont_inv j).comp Prod.snd
      valid := fun q => by
        have hp : toF (toF.symm q) = q := toF.apply_symm_apply q
        have hq1 : q.2.1 = colorWalkEnd G (e.word (toF.symm q)) (toF.symm q).2.1 :=
          (congrArg (fun z : B.Pt => z.2.1) hp).symm
        rw [hq1]; exact (colorWalk_reverse G _ _ (e.valid _)).1
      mem_tgt := fun q => by
        have hp : toF (toF.symm q) = q := toF.apply_symm_apply q
        have hq1 : q.2.1 = colorWalkEnd G (e.word (toF.symm q)) (toF.symm q).2.1 :=
          (congrArg (fun z : B.Pt => z.2.1) hp).symm
        rw [hq1, (colorWalk_reverse G _ _ (e.valid _)).2]; exact (toF.symm q).2.2
      bij := by
        convert toF.symm.bijective using 1
        funext q
        refine pt_ext rfl ?_
        have hp : toF (toF.symm q) = q := toF.apply_symm_apply q
        have hq1 : q.2.1 = colorWalkEnd G (e.word (toF.symm q)) (toF.symm q).2.1 :=
          (congrArg (fun z : B.Pt => z.2.1) hp).symm
        dsimp only; rw [hq1, (colorWalk_reverse G _ _ (e.valid _)).2] }

/-- Transitivity `A ≃ B → B ≃ C → A ≃ C`. -/
def TaggedEquiv.trans {G : ColorGraph V I} {A B C : TaggedClopen V}
    (e₁ : TaggedEquiv G A B) (e₂ : TaggedEquiv G B C) : TaggedEquiv G A C := by
  let f₁ : A.Pt → B.Pt := fun p => ⟨e₁.tgtIdx p, ⟨colorWalkEnd G (e₁.word p) p.2.1, e₁.mem_tgt p⟩⟩
  have hlc : ∀ i : A.Idx, IsLocallyConstant (fun x : A.set i => (e₁.word ⟨i, x⟩ ++ e₂.word (f₁ ⟨i, x⟩), e₂.tgtIdx (f₁ ⟨i, x⟩))) := by
    intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let p : A.Pt := ⟨i, x⟩
    let q : B.Pt := f₁ p
    have hev1 := (IsLocallyConstant.iff_eventually_eq _).mp ((e₁.word_lc i).prodMk (e₁.tgtIdx_lc i)) x
    have hev2 := (IsLocallyConstant.iff_eventually_eq _).mp ((e₂.word_lc q.1).prodMk (e₂.tgtIdx_lc q.1)) q.2
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev2
    have hcont : Continuous (fun y : A.set i => colorWalkEnd G (e₁.word p) y.1) :=
      (colorWalkEnd_continuous G (e₁.word p)).comp continuous_subtypeVal
    filter_upwards [hev1, hcont.continuousAt.preimage_mem_nhds hev2] with y hy1 hy2
    have hw1 : e₁.word ⟨i, y⟩ = e₁.word p := congrArg Prod.fst hy1
    have hj1 : e₁.tgtIdx ⟨i, y⟩ = q.1 := congrArg Prod.snd hy1
    have hfy_mem : colorWalkEnd G (e₁.word p) y.1 ∈ B.set q.1 := by
      have hm := e₁.mem_tgt ⟨i, y⟩; rw [hw1, hj1] at hm; exact hm
    have h2 := hy2 ⟨colorWalkEnd G (e₁.word p) y.1, hfy_mem⟩ rfl
    have hfq : f₁ ⟨i, y⟩ = ⟨q.1, ⟨colorWalkEnd G (e₁.word p) y.1, hfy_mem⟩⟩ :=
      pt_ext hj1 (congrArg (fun u => colorWalkEnd G u y.1) hw1)
    rw [hfq, hw1]
    change (e₁.word p ++ e₂.word ⟨q.1, ⟨colorWalkEnd G (e₁.word p) y.1, hfy_mem⟩⟩,
        e₂.tgtIdx ⟨q.1, ⟨colorWalkEnd G (e₁.word p) y.1, hfy_mem⟩⟩) =
      (e₁.word p ++ e₂.word q, e₂.tgtIdx q)
    exact Prod.ext (congrArg (e₁.word p ++ ·) (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
  refine
    { word := fun p => e₁.word p ++ e₂.word (f₁ p)
      tgtIdx := fun p => e₂.tgtIdx (f₁ p)
      word_lc := fun i => (hlc i).comp Prod.fst
      tgtIdx_lc := fun i => (hlc i).comp Prod.snd
      valid := fun p => (colorWalkValid_append G _ _ _).mpr ⟨e₁.valid p, e₂.valid (f₁ p)⟩
      mem_tgt := fun p => by rw [colorWalkEnd_append]; exact e₂.mem_tgt (f₁ p)
      bij := by
        convert e₂.bij.comp e₁.bij using 1
        funext p; exact pt_ext rfl (colorWalkEnd_append G _ _ _) }

/-- Direct sum `A₁ ≃ B₁ → A₂ ≃ B₂ → A₁ + A₂ ≃ B₁ + B₂`. -/
def TaggedEquiv.sumCongr {G : ColorGraph V I} {A₁ B₁ A₂ B₂ : TaggedClopen V}
    (e₁ : TaggedEquiv G A₁ B₁) (e₂ : TaggedEquiv G A₂ B₂) :
    TaggedEquiv G (A₁.add A₂) (B₁.add B₂) where
  word := fun p => match p with | ⟨Sum.inl i, x⟩ => e₁.word ⟨i, x⟩ | ⟨Sum.inr j, y⟩ => e₂.word ⟨j, y⟩
  tgtIdx := fun p => match p with | ⟨Sum.inl i, x⟩ => Sum.inl (e₁.tgtIdx ⟨i, x⟩) | ⟨Sum.inr j, y⟩ => Sum.inr (e₂.tgtIdx ⟨j, y⟩)
  word_lc := fun i => by cases i; exact e₁.word_lc _; exact e₂.word_lc _
  tgtIdx_lc := fun i => by cases i; exact (e₁.tgtIdx_lc _).comp Sum.inl; exact (e₂.tgtIdx_lc _).comp Sum.inr
  valid := fun p => by rcases p with ⟨i | j, x⟩; exact e₁.valid ⟨i, x⟩; exact e₂.valid ⟨j, x⟩
  mem_tgt := fun p => by rcases p with ⟨i | j, x⟩; exact e₁.mem_tgt ⟨i, x⟩; exact e₂.mem_tgt ⟨j, x⟩
  bij := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁ | j₁, x₁⟩ ⟨i₂ | j₂, x₂⟩ h
      · have h' : (⟨e₁.tgtIdx ⟨i₁, x₁⟩, ⟨colorWalkEnd G (e₁.word ⟨i₁, x₁⟩) x₁.1, e₁.mem_tgt ⟨i₁, x₁⟩⟩⟩ : B₁.Pt) =
            ⟨e₁.tgtIdx ⟨i₂, x₂⟩, ⟨colorWalkEnd G (e₁.word ⟨i₂, x₂⟩) x₂.1, e₁.mem_tgt ⟨i₂, x₂⟩⟩⟩ :=
          pt_ext (Sum.inl.inj (congrArg Sigma.fst h)) (congrArg (fun z : (B₁.add B₂).Pt => z.2.1) h)
        have hinj := e₁.bij.1 h'
        exact pt_ext (congrArg Sum.inl (congrArg Sigma.fst hinj)) (congrArg (fun z : A₁.Pt => z.2.1) hinj)
      · have := congrArg Sigma.fst h; cases this
      · have := congrArg Sigma.fst h; cases this
      · have h' : (⟨e₂.tgtIdx ⟨j₁, x₁⟩, ⟨colorWalkEnd G (e₂.word ⟨j₁, x₁⟩) x₁.1, e₂.mem_tgt ⟨j₁, x₁⟩⟩⟩ : B₂.Pt) =
            ⟨e₂.tgtIdx ⟨j₂, x₂⟩, ⟨colorWalkEnd G (e₂.word ⟨j₂, x₂⟩) x₂.1, e₂.mem_tgt ⟨j₂, x₂⟩⟩⟩ :=
          pt_ext (Sum.inr.inj (congrArg Sigma.fst h)) (congrArg (fun z : (B₁.add B₂).Pt => z.2.1) h)
        have hinj := e₂.bij.1 h'
        exact pt_ext (congrArg Sum.inr (congrArg Sigma.fst hinj)) (congrArg (fun z : A₂.Pt => z.2.1) hinj)
    · rintro ⟨i | j, y⟩
      · obtain ⟨p, hp⟩ := e₁.bij.2 ⟨i, y⟩
        exact ⟨⟨Sum.inl p.1, p.2⟩,
          pt_ext (congrArg Sum.inl (congrArg Sigma.fst hp)) (congrArg (fun z : B₁.Pt => z.2.1) hp)⟩
      · obtain ⟨p, hp⟩ := e₂.bij.2 ⟨j, y⟩
        exact ⟨⟨Sum.inr p.1, p.2⟩,
          pt_ext (congrArg Sum.inr (congrArg Sigma.fst hp)) (congrArg (fun z : B₂.Pt => z.2.1) hp)⟩

/-- Reindexing equivalence for `TaggedClopen`: if `e : A.Idx ≃ B.Idx` with `A.set i = B.set (e i)`,
then `A ≃ B` via the empty word! -/
def TaggedEquiv.reindex (G : ColorGraph V I) {A B : TaggedClopen V}
    (e : A.Idx ≃ B.Idx) (hset : ∀ i, A.set i = B.set (e i)) : TaggedEquiv G A B where
  word := fun _ => []
  tgtIdx := fun p => e p.1
  word_lc := fun _ => .const []
  tgtIdx_lc := fun i => .const (e i)
  valid := fun _ => trivial
  mem_tgt := fun p => hset p.1 ▸ p.2.2
  bij := ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h =>
    pt_ext (e.injective (congrArg Sigma.fst h)) (congrArg (fun z : B.Pt => z.2.1) h),
    fun ⟨j, y⟩ => ⟨⟨e.symm j, ⟨y.1, by rw [hset, e.apply_symm_apply]; exact y.2⟩⟩,
      pt_ext (e.apply_symm_apply j) rfl⟩⟩

/-- Associativity and commutativity of `TaggedClopen.add`! -/
def TaggedEquiv.addAssoc (G : ColorGraph V I) (A B C : TaggedClopen V) :
    TaggedEquiv G ((A.add B).add C) (A.add (B.add C)) :=
  TaggedEquiv.reindex G (Equiv.sumAssoc A.Idx B.Idx C.Idx) (fun i => by rcases i with (i | i) | i <;> rfl)

def TaggedEquiv.addComm (G : ColorGraph V I) (A B : TaggedClopen V) :
    TaggedEquiv G (A.add B) (B.add A) :=
  TaggedEquiv.reindex G (Equiv.sumComm A.Idx B.Idx) (fun i => by cases i <;> rfl)

/-- Splitting a disjoint union of two clopens `U ∪ W` into `single U + single W`! -/
def TaggedEquiv.unionDisj (G : ColorGraph V I) {U W : Set V} (hU : IsClopen U) (hW : IsClopen W)
    (hdj : Disjoint U W) :
    TaggedEquiv G ((TaggedClopen.single U hU).add (TaggedClopen.single W hW))
      (TaggedClopen.single (U ∪ W) (hU.union hW)) where
  word := fun _ => []
  tgtIdx := fun _ => ()
  word_lc := fun _ => .const []
  tgtIdx_lc := fun _ => .const ()
  valid := fun _ => trivial
  mem_tgt := fun p => by rcases p with ⟨⟨⟩ | ⟨⟩, x⟩; exact Or.inl x.2; exact Or.inr x.2
  bij := ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h => by
    have hx : x₁.1 = x₂.1 := congrArg (fun z : (TaggedClopen.single (U ∪ W) _).Pt => z.2.1) h
    rcases i₁ with ⟨⟩ | ⟨⟩ <;> rcases i₂ with ⟨⟩ | ⟨⟩
    · exact pt_ext rfl hx
    · exact (Set.disjoint_left.mp hdj x₁.2 (hx ▸ x₂.2)).elim
    · exact (Set.disjoint_left.mp hdj x₂.2 (hx.symm ▸ x₁.2)).elim
    · exact pt_ext rfl hx,
    fun ⟨⟨⟩, ⟨x, hx⟩⟩ => by
      rcases hx with h1 | h2
      · exact ⟨⟨Sum.inl (), ⟨x, h1⟩⟩, rfl⟩
      · exact ⟨⟨Sum.inr (), ⟨x, h2⟩⟩, rfl⟩⟩

/-- Splitting `(r + k) U ≃ k U + r U`. -/
def TaggedEquiv.copiesAdd (G : ColorGraph V I) (a b : ℕ) (U : Set V) (hU : IsClopen U) :
    TaggedEquiv G ((TaggedClopen.copies a U hU).add (TaggedClopen.copies b U hU))
      (TaggedClopen.copies (a + b) U hU) :=
  TaggedEquiv.reindex G finSumFinEquiv (fun i => by cases i <;> rfl)


end WordEquiv
end Words
end Paper3
