import Mathlib.Topology.Connected.Separation
import Paper7.Packing

/-! # Paper 7, §1.1. Adding unchanged copies and composing adjacent bijections -/

open Function Filter Set
namespace Paper7

variable {G X : Type*} [Group G] [MulAction G X] {i j k n : ℕ}

theorem Packs.restrict [MeasurableSpace X] (h : Packs G X i j) (hk : k ≤ i) :
    Packs G X k j := by
  obtain ⟨l,hf,hm,hi⟩ := h
  let f : X × Fin k → X × Fin i := fun p => (p.1,p.2.castLE hk)
  have hf' : Measurable f :=
    measurable_fst.prodMk ((measurable_of_finite (Fin.castLE hk)).comp measurable_snd)
  have hin : Injective f := fun _ _ e => Prod.ext (congrArg (Prod.fst (β := Fin i)) e)
    (Fin.ext (congrArg (fun p => p.2.val) e))
  exact ⟨l ∘ f,hf.subset (range_comp_subset_range _ _), fun t => (hm t).preimage hf',
    hi.comp hin⟩

variable [TopologicalSpace X] [CompactSpace X]

namespace ClopenEquiv

theorem refl (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] [CompactSpace X]
    (i : ℕ) : ClopenEquiv G X i i := by
  let l : Code G X i i := fun p => (1,p.2)
  have hl : IsLocallyConstant l :=
    ((IsLocallyConstant.iff_continuous _).mpr continuous_snd).comp (fun t => ((1 : G),t))
  have e : dispatch l = id := by ext <;> simp [dispatch,l]
  exact ⟨l,hl.range_finite,hl,e ▸ bijective_id⟩

/-- Tag zero is unchanged. All other tags run the old map. -/
def add (l : Code G X i j) : Code G X (i+1) (j+1) := fun p =>
  Fin.cases (1,0) (fun a => ((l (p.1,a)).1,(l (p.1,a)).2.succ)) p.2

theorem add_one (h : ClopenEquiv G X i j) : ClopenEquiv G X (i+1) (j+1) := by
  obtain ⟨l,_,hl,hi,hs⟩ := h
  have ha : IsLocallyConstant (add l) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x,a⟩
    have he := (IsLocallyConstant.iff_eventually_eq _).mp
      ((IsLocallyConstant.iff_continuous _).mpr continuous_snd) (x,a)
    revert he
    induction a using Fin.cases with
    | zero =>
      intro he
      filter_upwards [he] with p hp
      change p.2 = 0 at hp
      simp [add,hp]
    | succ a =>
      intro he
      have hh := (IsLocallyConstant.iff_eventually_eq _).mp
        (hl.comp_continuous (continuous_fst.prodMk (continuous_const (y := a)))) (x,a.succ)
      filter_upwards [he,hh] with p hp hq
      change p.2 = a.succ at hp
      change l (p.1,a) = l (x,a) at hq
      simp [add,hp,hq]
  refine ⟨_,ha.range_finite,ha,?_,?_⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ e
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp [dispatch,add] at e ⊢
    · exact e
    · exact (Fin.succ_ne_zero _ e.2.symm).elim
    · rename_i a b
      exact Prod.mk.inj (hi (a₁ := (x,a)) (a₂ := (y,b)) (Prod.ext e.1 e.2))
  · rintro ⟨y,b⟩
    induction b using Fin.cases with
    | zero => exact ⟨(y,0),by simp [dispatch,add]⟩
    | succ b =>
      obtain ⟨⟨x,a⟩,e⟩ := hs (y,b)
      refine ⟨(x,a.succ),?_⟩
      simpa [dispatch,add] using e

variable [ContinuousConstSMul G X]

omit [CompactSpace X] in
theorem continuous_dispatch {l : Code G X i j} (hl : IsLocallyConstant l) :
    Continuous (dispatch l) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : Continuous (fun q : X × Fin i => ((l p).1 • q.1, (l p).2)) :=
    (continuous_fst.const_smul _).prodMk continuous_const
  apply h.continuousAt.congr
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl p] with q hq
  simp [dispatch,hq]

theorem trans (h : ClopenEquiv G X i j) (h' : ClopenEquiv G X j k) :
    ClopenEquiv G X i k := by
  obtain ⟨l,_,hl,bl⟩ := h
  obtain ⟨m,_,hm,bm⟩ := h'
  let f : Code G X i k := fun p => ((m (dispatch l p)).1 * (l p).1, (m (dispatch l p)).2)
  have hf : IsLocallyConstant f := (hl.prodMk
    (hm.comp_continuous (continuous_dispatch hl))).comp fun u => (u.2.1 * u.1.1,u.2.2)
  have he : dispatch f = dispatch m ∘ dispatch l := by
    funext p
    simp [dispatch,f,mul_smul]
  exact ⟨f,hf.range_finite,hf,by rw [he]; exact bm.comp bl⟩

variable [T2Space X]

/-- Inversion retains the inverse of the word on each image piece. -/
theorem inverse_code {l : Code G X i j} (hl : IsLocallyConstant l) (bl : Bijective (dispatch l)) :
    ∃ m : Code G X j i, IsLocallyConstant m ∧ Bijective (dispatch m) ∧
      ∀ q, ∃ p, (m q).1 = (l p).1⁻¹ := by
  let e := Equiv.ofBijective (dispatch l) bl
  have hc : Continuous e.symm := (e.toHomeomorphOfContinuousClosed
    (continuous_dispatch hl) (continuous_dispatch hl).isClosedMap).symm.continuous
  let m : Code G X j i := fun q => ((l (e.symm q)).1⁻¹,(e.symm q).2)
  have hm : IsLocallyConstant m := ((hl.comp_continuous hc).prodMk
    ((IsLocallyConstant.iff_continuous _).mpr hc.snd)).comp (fun a => (a.1.1⁻¹,a.2))
  have he : dispatch m = e.symm := by
    funext q
    obtain ⟨p,rfl⟩ := e.surjective q
    simp only [dispatch,m,e.symm_apply_apply]
    exact Prod.ext (inv_smul_smul _ _) rfl
  exact ⟨m,hm,by rw [he]; exact e.symm.bijective, fun q => ⟨e.symm q,rfl⟩⟩

theorem symm (h : ClopenEquiv G X i j) : ClopenEquiv G X j i := by
  obtain ⟨l,_,hl,bl⟩ := h
  obtain ⟨m,hm,bm,_⟩ := inverse_code hl bl
  exact ⟨m,hm.range_finite,hm,bm⟩

end ClopenEquiv
end Paper7
