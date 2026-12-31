import Paper7.TypeDisplay

/-! # Paper 7, §2.1. Splicing labeled Borel sets in an ambient action

The two displays may have different sets of labels and neither image has
to be invariant. Every move on the reverse branch is inverted.
-/

open Set Function Classical
namespace Paper7.Types

theorem display_splice {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]
    (A B : Display X) (u : A.Y → B.Y) (v : B.Y → A.Y)
    (hu : MeasurableEmbedding u) (hv : MeasurableEmbedding v)
    (U V : Finset G)
    (fu : ∀ a, ∃ g ∈ U, g • A.pt a = B.pt (u a))
    (fv : ∀ b, ∃ g ∈ V, g • B.pt b = A.pt (v b)) :
    ∃ e : A.Y ≃ᵐ B.Y, ∀ a, ∃ g ∈ U ∪ V.image Inv.inv, g • A.pt a = B.pt (e a) := by
  cases isEmpty_or_nonempty B.Y with
  | inl empty =>
    have h : Bijective u := ⟨hu.injective, fun b => isEmptyElim b⟩
    let e := Equiv.ofBijective u h
    have m : Measurable e.symm := by
      intro s hs
      rw [← e.image_eq_preimage_symm]
      exact hu.measurableSet_image' hs
    refine ⟨⟨e,hu.measurable,m⟩,fun a => isEmptyElim (u a)⟩
  | inr hne =>
    obtain ⟨s,hs,hc,hit⟩ := spare hu hv
    let w := fun a => if a ∈ s then u a else hv.invFun a
    have mw : Measurable w := Measurable.ite hs hu.measurable hv.measurable_invFun
    have off (a) (ha : a ∉ s) : v (w a) = a := by
      obtain ⟨b,rfl⟩ := hc ha
      rw [show w (v b) = hv.invFun (v b) from ite_eq_right ha, hv.leftInverse_invFun b]
    have bij : Bijective w :=
      bijective_splice hu.injective hv.injective s hit w (fun _ ha => ite_eq_left ha) off
    let e := Equiv.ofBijective w bij
    have mi : Measurable e.symm := by
      intro t ht
      rw [← e.image_eq_preimage_symm]
      exact (mw.measurableEmbedding bij.1).measurableSet_image' ht
    refine ⟨⟨e,mw,mi⟩,fun a => ?_⟩
    change ∃ g ∈ U ∪ V.image Inv.inv, g • A.pt a = B.pt (w a)
    by_cases ha : a ∈ s
    · obtain ⟨g,hg,eg⟩ := fu a
      exact ⟨g,Finset.mem_union_left _ hg,by rw [show w a = u a from ite_eq_left ha,eg]⟩
    · obtain ⟨g,hg,eg⟩ := fv (w a)
      rw [off a ha] at eg
      exact ⟨g⁻¹,Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv hg),
        by rw [← eg,inv_smul_smul]⟩

end Paper7.Types

namespace Paper7
variable {G X Y : Type} [Group G] [MulAction G Y] [MeasurableSpace X] {i j : ℕ}

/-- Packing copies of the embedded set by finitely many ambient moves. -/
def RelativePacks (G : Type) [Group G] [MulAction G Y] (e : X → Y) (i j : ℕ) : Prop :=
  ∃ (f : X × Fin i → X × Fin j) (U : Finset G), Measurable f ∧ Injective f ∧
    ∀ a, ∃ g ∈ U, g • e a.1 = e (f a).1

private def displayed [StandardBorelSpace X] [MeasurableSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) (n : ℕ) : Types.Display Y where
  Y := X × Fin n
  pt := e ∘ Prod.fst
  mp := he.measurable.comp measurable_fst
  labels := ⟨n,Prod.snd,measurable_snd,fun _ _ h =>
    Prod.ext (he.injective (congrArg Prod.fst h)) (congrArg (Prod.snd (α := Y)) h)⟩

private def incline (X : Type) (h : i ≤ j) (a : X × Fin i) : X × Fin j :=
  (a.1,Fin.castLE h a.2)

private theorem incl_embedding [StandardBorelSpace X] (h : i ≤ j) :
    MeasurableEmbedding (incline X h) := by
  have m : Measurable (incline X h) :=
    measurable_fst.prodMk ((measurable_of_finite (Fin.castLE h)).comp measurable_snd)
  apply m.measurableEmbedding
  intro a b eq
  exact Prod.ext (congrArg (Prod.fst (β := Fin j)) eq) (Fin.ext (congrArg (fun p : X × Fin j => p.2.val) eq))

/-- Restrict the larger source to i+1 tags, then splice against inclusion. -/
theorem RelativePacks.spare_copy [StandardBorelSpace X] [MeasurableSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) (h : RelativePacks G e j i) (hlt : i < j) :
    ∃ (w : X × Fin i ≃ᵐ X × Fin (i+1)) (S : Finset G),
      ∀ a, ∃ g ∈ S, g • e a.1 = e (w a).1 := by
  classical
  obtain ⟨f,U,mf,fi,hf⟩ := h
  obtain ⟨w,hw⟩ := Types.display_splice (displayed he i) (displayed he (i+1))
    (incline X (Nat.le_succ i)) (f ∘ incline X hlt)
    (incl_embedding _) ((mf.measurableEmbedding fi).comp (incl_embedding _))
    ({1} : Finset G) U (fun a => ⟨1,Finset.mem_singleton_self _,one_smul G (e a.1)⟩)
    (fun b => hf (incline X hlt b))
  exact ⟨w,_,hw⟩

end Paper7
