import Paper7.StoneSpliceCore

/-! # Paper 7 §2.3. One open piece and finitely many closed pieces

The distinguished move is inclusion with a fixed tag. Each inverse
label records both the inverse group element and the original input tag.
Its fiber among the unused points is the intersection of the closed
remainder with the compact image of a clopen set.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Stone
variable {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X] {m : ℕ}

namespace Splice

private theorem cont (l : Code G X m 1) (hl : IsLocallyConstant l) :
    Continuous (fun p => (l p).1 • p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply ((continuous_fst.const_smul (l p).1 :
    Continuous (fun q : X × Fin m => (l p).1 • q.1))).continuousAt.congr
  filter_upwards [hl.eventually_eq p] with q hq
  rw [hq]
  rfl

private theorem open_shift (l : Code G X m 1) (hl : IsLocallyConstant l) (c : Fin m) :
    IsOpenMap (fun x => (l (x,c)).1 • x) := by
  intro U hu
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x,hx,rfl⟩
  let A := {z | l (z,c) = l (x,c)}
  have a : IsOpen A :=
    (hl.isClopen_fiber _).isOpen.preimage (continuous_id.prodMk continuous_const)
  refine ⟨_,?_,isOpenMap_smul (l (x,c)).1 _ (hu.inter a),⟨x,⟨hx,rfl⟩,rfl⟩⟩
  rintro _ ⟨z,⟨hz,e⟩,rfl⟩
  refine ⟨z,hz,?_⟩
  change (l (z,c)).1 • z = (l (x,c)).1 • z
  rw [show l (z,c) = l (x,c) from e]

end Splice

variable [CompactSpace X] [T2Space X] {B : Set X}

theorem split_of_pack (cl : IsClopen B) (hm : 2 ≤ m) (p : Pack G B m 1) :
    Split G B m := by
  obtain ⟨l,hl,toB,inj⟩ := p
  let V : Set (X × Fin m) := B ×ˢ univ
  let c : Fin m := ⟨0,by omega⟩
  let f : X → X × Fin m := fun x => (x,c)
  let g : X × Fin m → X := fun p => (l p).1 • p.1
  have cg : Continuous g := Splice.cont l hl
  have cv : IsClosed V := cl.isClosed.prod isClosed_univ
  have hf : MapsTo f B V := fun _ h => ⟨h,mem_univ _⟩
  have fi : InjOn f B := fun _ _ _ _ h => congrArg Prod.fst h
  have hg : MapsTo g V B := fun _ h => (toB h).1
  have gi : InjOn g V := fun _ a _ b h => inj a b (Prod.ext h (Subsingleton.elim _ _))
  obtain ⟨D,sub,op,rem,link⟩ := Splice.open_piece cl (cv.isCompact.image cg).isClosed
    hf hg gi (Splice.open_shift l hl c)
  let u : G × Fin m := (1,c)
  let back : X × Fin m → G × Fin m := fun p => ((l p).1⁻¹,p.2)
  have bc : IsLocallyConstant back := by
    have snd : IsLocallyConstant (fun p : X × Fin m => p.2) :=
      (IsLocallyConstant.iff_continuous _).mpr continuous_snd
    exact hl.comp₂ snd fun a j => (a.1⁻¹,j)
  let a : X → G × Fin m := fun x =>
    if h : x ∈ B \ D then back (rem h).choose else u
  have inside (x) (hx : x ∈ D) : a x = u := dite_eq_right (fun h => h.2 hx)
  have reverse (x) (hx : x ∈ B \ D) :
      ∃ q ∈ V, g q = x ∧ a x = back q :=
    ⟨(rem hx).choose,(rem hx).choose_spec.1,(rem hx).choose_spec.2,dite_eq_left hx⟩
  refine ⟨D,u,a,op,sub,inside,?_,?_,?_⟩
  · apply (bc.range_finite.insert u).subset
    rintro _ ⟨x,rfl⟩
    by_cases h : x ∈ B \ D
    · obtain ⟨q,_,_,e⟩ := reverse x h
      exact .inr ⟨q,e.symm⟩
    · exact .inl (dite_eq_right h)
  · intro t
    have eq : (B \ D) ∩ {x | a x = t} = (B \ D) ∩ g '' (V ∩ {q | back q = t}) := by
      ext x
      refine and_congr_right fun hx => ?_
      obtain ⟨q,hq,e,r⟩ := reverse x hx
      constructor
      · intro h
        exact ⟨q,⟨hq,r.symm.trans h⟩,e⟩
      · rintro ⟨w,⟨hw,t'⟩,ew⟩
        exact r.trans ((congrArg back (gi hq hw (e.trans ew.symm))).trans t')
    rw [eq]
    exact (cl.isClosed.inter op.isClosed_compl).inter
      ((cv.inter (bc.isClopen_fiber t).isClosed).isCompact.image cg).isClosed
  · apply Splice.bijection hf fi hg gi sub link
    · intro x hx
      rw [inside x hx]
      exact Prod.ext (one_smul G x) rfl
    · intro x hx
      obtain ⟨q,hq,e,r⟩ := reverse x hx
      have h : ((a x).1 • x,(a x).2) = q := by
        rw [r,← e]
        exact Prod.ext (inv_smul_smul (l q).1 q.1) rfl
      rw [h]
      exact ⟨hq,e⟩

end Paper7.Stone
