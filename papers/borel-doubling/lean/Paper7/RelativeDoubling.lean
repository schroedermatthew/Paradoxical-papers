import Paper7.RelativeSplice
import Paper7.Doubling
import Paper7.OrderSites

/-! # Paper 7, §2.1. Finite translates of omissions inside a Borel subset

Use an ambient action on Y and an embedding e of X. Applied moves need
only stay inside the image when they are actually chosen.
-/

noncomputable section
open Function Set Classical
namespace Paper7

variable {G X Y : Type} [Group G] [MulAction G Y] [MeasurableSpace X] {e : X → Y}

omit [MeasurableSpace X] in
private theorem products_of_iterates (F z : X → X) (S U : Finset G)
    (hs : ∀ x, ∃ g ∈ S, g • e x = e (F x)) (hu : ∀ x, ∃ g ∈ U, g • e x = e (z x))
    (n : ℕ) : ∃ T : Finset G, ∀ x, ∃ g ∈ T, g • e x = e (F^[n] (z x)) := by
  induction n with
  | zero => exact ⟨U,hu⟩
  | succ n ih =>
    obtain ⟨T,ht⟩ := ih
    refine ⟨Finset.image₂ (· * ·) S T,fun x => ?_⟩
    obtain ⟨g,hg,eg⟩ := ht x
    obtain ⟨h,hh,eh⟩ := hs (F^[n] (z x))
    exact ⟨h*g,Finset.mem_image₂.mpr ⟨h,hh,g,hg,rfl⟩,by rw [mul_smul,eg,eh,iterate_succ_apply']⟩

/-- Apply the first successful inverse move into the omissions, then use
the two layers for that move. Membership in the omissions includes staying in X. -/
theorem RelativePacks.doubling_iff_cover [StandardBorelSpace X] [MeasurableSpace Y]
    (he : MeasurableEmbedding e) (hg : ∀ g : G, Measurable (fun y : Y => g • y)) :
    RelativePacks G e 2 1 ↔
    ∃ (F : X → X) (S U : Finset G), Measurable F ∧ Injective F ∧
      (∀ x, ∃ g ∈ S, g • e x = e (F x)) ∧
      ∀ x, ∃ g ∈ U, g • e x ∈ e '' (range F)ᶜ := by
  constructor
  · rintro ⟨f,T,mf,hi,hf⟩
    let F := fun x => (f (x,0)).1
    refine ⟨F,T,T,mf.fst.comp (measurable_id.prodMk measurable_const),?_,
      fun x => hf (x,0),fun x => ?_⟩
    · intro a b h
      exact congrArg Prod.fst (hi (a₁ := (a,0)) (a₂ := (b,0))
        (Prod.ext h (Subsingleton.elim _ _)))
    obtain ⟨g,ht,eg⟩ := hf (x,1)
    refine ⟨g,ht,(f (x,1)).1,?_,eg.symm⟩
    rintro ⟨y,hy⟩
    exact zero_ne_one (congrArg Prod.snd (hi (a₁ := (y,0)) (a₂ := (x,1))
      (Prod.ext hy (Subsingleton.elim _ _))))
  rintro ⟨F,S,U,mF,hi,hs,hu⟩
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨fun p => (p.1,0),∅,measurable_fst.prodMk measurable_const,
      fun a => isEmptyElim a.1,fun a => isEmptyElim a.1⟩
  | inr h =>
    let P (x : X) (i : ↥U) := i.val • e x ∈ e '' (range F)ᶜ
    have mP (i) : MeasurableSet {x | P x i} :=
      (he.measurableSet_image' (mF.measurableEmbedding hi).measurableSet_range.compl).preimage
        ((hg _).comp he.measurable)
    have hit (x) : ∃ i, P x i := by
      obtain ⟨g,hg',eg⟩ := hu x
      exact ⟨⟨g,hg'⟩,eg⟩
    let : Nonempty (↥U) := ⟨(hit (Classical.arbitrary X)).choose⟩
    obtain ⟨c,mc,hc⟩ := Ordering.finite_choice P mP hit
    let z (x) := he.invFun ((c x).val • e x)
    have hz (x) : z x ∉ range F ∧ (c x).val • e x = e (z x) := by
      obtain ⟨y,hy,ey⟩ := hc x
      unfold z
      rw [← ey,he.leftInverse_invFun]
      exact ⟨hy,rfl⟩
    have mz : Measurable z := he.measurable_invFun.comp (Ordering.measurable_switch mc
      (fun i x => i.val • e x) (fun i => (hg i.val).comp he.measurable))
    let b := Fintype.equivFin (↥U)
    let k (i : ↥U × Fin 2) := 2 * (b i.1).val + i.2.val
    let tag (p : X × Fin 2) := (c p.1,p.2)
    have mt (i : ↥U × Fin 2) : MeasurableSet {p | tag p = i} := by
      rw [show {p | tag p = i} = Prod.fst ⁻¹' {x | c x = i.1} ∩ Prod.snd ⁻¹' {i.2} by
        ext p; simp [tag,Prod.ext_iff]]
      exact ((mc _).preimage measurable_fst).inter (measurable_snd (measurableSet_singleton _))
    let f (p : X × Fin 2) := F^[k (tag p)] (z p.1)
    have mf : Measurable f := Ordering.measurable_switch mt
      (fun i p => F^[k i] (z p.1)) (fun i => (mF.iterate _).comp (mz.comp measurable_fst))
    choose T ht using products_of_iterates F z S U hs (fun x => ⟨_,(c x).property,(hz x).2⟩)
    refine ⟨fun p => (f p,0),Finset.univ.biUnion (fun i => T (k i)),
      mf.prodMk measurable_const,?_,fun p => ?_⟩
    · intro p q eq
      have a : f p = f q := congrArg Prod.fst eq
      obtain ⟨hl,heq⟩ := Doubling.layers hi (hz p.1).1 (hz q.1).1 a
      change 2 * (b (c p.1)).val + p.2.val = 2 * (b (c q.1)).val + q.2.val at hl
      have htag : c p.1 = c q.1 := b.injective (Fin.ext (by omega))
      have h' := (hz p.1).2
      rw [heq,htag,← (hz q.1).2] at h'
      exact Prod.ext (he.injective (MulAction.injective _ h')) (Fin.ext (by omega))
    · obtain ⟨g,htg,eg⟩ := ht (k (tag p)) p.1
      exact ⟨g,Finset.mem_biUnion.mpr ⟨tag p,Finset.mem_univ _,htg⟩,eg⟩

end Paper7
