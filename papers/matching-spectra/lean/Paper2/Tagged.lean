import Paper2.Cells

/-! Use any one of the equal cells as a reference. The map on each
copy preserves values even for clopens that cut across several copies. -/

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Cells
open Avoidance

variable {X Q : Type*} [TopologicalSpace X] [AddCommMonoid Q] {μ : Set X → Q}
  {n : ℕ} {D R : Set X}

private theorem glue {P : Fin n → Set X} (hs : ⋃ i, P i = D)
    (hp : Pairwise fun i j => Disjoint (P i) (P j)) (e : ∀ i, R ≃ₜ P i) :
    ∃ F : R × Fin n → D, Continuous F ∧ Function.Bijective F ∧
      ∀ i x, (F (x,i)).val = (e i x).val := by
  have sub (i : Fin n) : P i ⊆ D := hs ▸ Set.subset_iUnion P i
  let F : R × Fin n → D := fun z => ⟨(e z.2 z.1).val,sub z.2 (e z.2 z.1).property⟩
  refine ⟨F,?_,⟨?_,?_⟩,fun _ _ => rfl⟩
  · apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro z
    have h : Continuous (fun t : R × Fin n => (e z.2 t.1).val) :=
      continuous_subtypeVal.comp ((e z.2).continuous.comp continuous_fst)
    apply h.continuousAt.congr
    have ht : IsOpen {t : R × Fin n | t.2 = z.2} :=
      (isOpen_discrete ({z.2} : Set (Fin n))).preimage continuous_snd
    filter_upwards [ht.mem_nhds (show z ∈ {t : R × Fin n | t.2 = z.2} from rfl)] with t h
    change t.2 = z.2 at h
    rw [h]
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    have he : (e i x).val = (e j y).val := congrArg Subtype.val h
    have hij : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (hp hn) (e i x).property (he.symm ▸ (e j y).property)
    subst j
    rw [(e i).injective (Subtype.ext he)]
  · rintro ⟨x,hx⟩
    rw [← hs] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y,hy⟩ := (e i).surjective ⟨x,hi⟩
    exact ⟨(y,i),Subtype.ext (show (e i y).val = x from congrArg (fun t : P i => t.val) hy)⟩

theorem tagged [CompactSpace X] [T2Space X] (hμ : ClopenValue μ)
    (hc : EqualCells μ) (hh : Homogeneous μ)
    (hv : ∀ A, IsClopen A → ClopenValue (value μ A)) : Tagged μ := by
  intro D hd hn n hpos
  obtain ⟨P,hP,hpair,hs,he⟩ := hc D hd hn n hpos
  let a : Fin n := ⟨0,hpos⟩
  let R := P a
  choose e hpres using fun i => hh R (P i) (hP a).1 (hP i).1
    (hP a).2 (hP i).2 (he a i)
  obtain ⟨F,hcF,hbij,hF⟩ := glue hs hpair e
  let : CompactSpace R := isCompact_iff_compactSpace.mp (hP a).1.1.isCompact
  let f : (R × Fin n) ≃ₜ D :=
    (Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hcF
      (hcF.isClosedMap)
  refine ⟨R,(hP a).1,(hP a).2,hv R (hP a).1,f,?_⟩
  intro U hu
  let T (i : Fin n) : Set R := {x | (x,i) ∈ U}
  have ht (i) : IsClopen (T i) := hu.preimage (continuous_id.prodMk continuous_const)
  let L (i : Fin n) : Set X := Subtype.val '' (e i '' T i)
  have hl (i) : IsClopen (L i) := by
    have hi : IsClopen (e i '' T i) := by
      rw [Homeomorph.image_eq_preimage_symm]
      exact (ht i).preimage (e i).symm.continuous
    exact ⟨(hP i).1.1.isClosedMap_subtypeVal _ hi.1,(hP i).1.2.isOpenMap_subtypeVal _ hi.2⟩
  have hdis : Pairwise fun i j => Disjoint (L i) (L j) := by
    intro i j hij
    exact (hpair hij).mono (by rintro _ ⟨x,_,rfl⟩; exact x.property)
      (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  have himage : Subtype.val '' (f '' U) = ⋃ i, L i := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨t,i⟩,ht,rfl⟩,rfl⟩
      exact Set.mem_iUnion.mpr ⟨i,_,⟨t,ht,rfl⟩,(hF i t).symm⟩
    · intro hx
      obtain ⟨i,_,⟨t,ht,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨_,⟨(t,i),ht,rfl⟩,hF i t⟩
  unfold value
  rw [himage,hμ.sum L hl hdis]
  exact Finset.sum_congr rfl fun i _ => hpres i (T i) (ht i)

end Paper2.Cells
