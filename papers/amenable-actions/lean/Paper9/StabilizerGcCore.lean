import Paper9.OrbitGPrincipal

/-! §9. Theorem G(c): pass to the normal core, its center
and the images in the faithful quotient. -/

open Set
open scoped Classical
namespace Paper9.OrbitG

variable {G Q : Type} [Group G] [Group Q]

theorem LocalIndex.quotient {K : Subgroup G} (h : LocalIndex K)
    (f : G →* Q) (sur : Function.Surjective f) (le : K ≤ f.ker) :
    LocallyFiniteGroup Q := by
  intro T
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  let S := T.image s
  let D := Subgroup.closure (↑S : Set G)
  let r := f.comp D.subtype
  have : IsMulFG D := Subgroup.isMulFG_iff.mpr ⟨S,rfl⟩
  have : (K.subgroupOf D).FiniteIndex :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mp (h D this)
  have : r.ker.FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := K.subgroupOf D) (fun _ hu => le hu)
  let e := QuotientGroup.quotientKerEquivRange r
  have : Finite r.range := Finite.of_equiv _ e.toEquiv
  apply (Set.toFinite (r.range : Set Q)).subset
  apply (Subgroup.closure_le _).mpr
  intro g hg
  exact ⟨⟨s g,Subgroup.subset_closure (Finset.mem_image_of_mem _ hg)⟩,hs g⟩

theorem core_center (W : Subgroup G) [W.FiniteIndex] (lf : LocallyFiniteGroup (W ⧸ Subgroup.center W))
    (J : Subgroup G) (le : W.normalCore ≤ J) (π : J →* Q) (sur : Function.Surjective π) :
    ∃ (U P : Subgroup Q) (_ : U.FiniteIndex) (_ : P.Normal), P ≤ U ∧
      (∀ w ∈ U, ∀ p ∈ P, w*p=p*w) ∧ LocallyFiniteGroup (Q ⧸ P) ∧
      ∀ p ∈ P, ∃ x : J, π x = p ∧ ∀ g ∈ W.normalCore, g*x.val=x.val*g := by
  let A := W.normalCore.subgroupOf J
  let Z := (Subgroup.center A).map A.subtype
  let P := Z.map π
  have z : Z.Normal := by unfold Z; infer_instance
  have n : P.Normal := z.map π sur
  refine ⟨A.map π,P,Subgroup.FiniteIndex.map_of_surjective A sur,n,
    Subgroup.map_mono (Subgroup.map_subtype_le _),?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [← map_mul,← map_mul]
    exact congrArg π (congrArg A.subtype ((Subgroup.mem_center_iff.mp hu) ⟨w,hw⟩))
  · let i : A →* W := (Subgroup.inclusion W.normalCore_le).comp
      (Subgroup.subgroupOfEquivOfLe le).toMonoidHom
    let f := (QuotientGroup.mk' (Subgroup.center W)).comp i
    let α := (QuotientGroup.mk' P).comp π
    refine (local_ker A f lf).quotient α ((QuotientGroup.mk'_surjective P).comp sur) ?_
    rintro _ ⟨u,hu,rfl⟩
    have t : i u ∈ Subgroup.center W := (QuotientGroup.eq_one_iff _).mp hu
    have c : u ∈ Subgroup.center A := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      exact Subtype.ext (Subtype.ext
        (congrArg (fun x : W => x.val) (Subgroup.mem_center_iff.mp t (i g))))
    exact (QuotientGroup.eq_one_iff _).mpr
      (show π u.val ∈ P from ⟨_,⟨u,c,rfl⟩,rfl⟩)
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨u.val,rfl,?_⟩
    intro g hg
    exact congrArg (fun x : A => x.val.val)
      (Subgroup.mem_center_iff.mp hu ⟨⟨g,le hg⟩,hg⟩)

end Paper9.OrbitG
