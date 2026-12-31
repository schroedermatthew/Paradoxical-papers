import Paper2.FiniteAvoidance
import Paper2.Cells

/-!
# Avoiding a finite list on a paired partition

Work on the disjoint cells U ∩ Wᵢ successively. A change supported in one
such cell preserves every paired image, because a bijection agreeing off
a set sends that set onto the same image.
-/

noncomputable section
open Classical TopologicalSpace

namespace Paper2.Graph.Named

variable {V Q : Type*} [TopologicalSpace V] {A B : Set V}
  {μ : Set A → Q} {ν : Set B → Q}

/-- Avoid all the specified graphs by changing only a single clopen cell. -/
def OnCell (μ : Set A → Q) (ν : Set B → Q) : Prop :=
  ∀ f : Preserving μ ν, ∀ D : Set A, IsClopen D → D.Nonempty →
    ∀ H : Finset (V ≃ₜ V), ∃ g : Preserving μ ν, (∀ x ∉ D, g.map x = f.map x) ∧
      ∀ x ∈ D, ∀ r ∈ H, r x.val ≠ (g.map x).val

private theorem OnCell.allow_empty (h : OnCell μ ν) (f : Preserving μ ν)
    (D : Set A) (hd : IsClopen D) (H : Finset (V ≃ₜ V)) :
    ∃ g : Preserving μ ν, (∀ x ∉ D, g.map x = f.map x) ∧
      ∀ x ∈ D, ∀ r ∈ H, r x.val ≠ (g.map x).val := by
  by_cases he : D.Nonempty
  · exact h f D hd he H
  exact ⟨f,fun _ _ => rfl,fun x hx => (he ⟨x,hx⟩).elim⟩

/-- Arbitrarily fine paired partitions are handled by one change per cell. -/
theorem OnCell.localAvoidance (h : OnCell μ ν) : LocalAvoidance μ ν := by
  intro f U hu m W _ hc hd H
  have run (t : Finset (Fin m)) :
      ∃ g ∈ Preserving.paired f W, (∀ x ∉ U, g.map x = f.map x) ∧
        ∀ i ∈ t, ∀ x ∈ U ∩ (W i : Set A), ∀ r ∈ H, r x.val ≠ (g.map x).val := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f,fun _ => rfl,fun _ _ => rfl,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨g,hg,hgfix,hgavoid⟩ := ih
      obtain ⟨k,hfix,havoid⟩ := h.allow_empty g _ (hu.inter (W i).isClopen) H
      have off (x : A) (hx : x ∉ W i) : k.map x = g.map x :=
        hfix x (fun h => hx h.2)
      have other {j : Fin m} (hj : j ≠ i) {x : A} (hx : x ∈ W j) : k.map x = g.map x :=
        off x (Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hj)) hx)
      refine ⟨k,?_,fun x hx => (hfix x (fun h => hx h.1)).trans (hgfix x hx),?_⟩
      · intro j
        rw [← hg j]
        by_cases hj : j = i
        · subst j
          apply compl_injective
          rw [← Homeomorph.image_compl,← Homeomorph.image_compl]
          exact Set.image_congr (fun x hx => off x hx)
        exact Set.image_congr (fun _ hx => other hj hx)
      · intro j hj x hx r hr
        rcases Finset.mem_insert.mp hj with rfl | ht
        · exact havoid x hx r hr
        have hne : j ≠ i := fun hji => hi (hji ▸ ht)
        rw [other hne hx.2]
        exact hgavoid j ht x hx r hr
  obtain ⟨g,hg,hfix,havoid⟩ := run Finset.univ
  refine ⟨g,hg,hfix,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hc x
  exact havoid i (Finset.mem_univ _) x ⟨hx,hi⟩

open Cells Avoidance
variable [AddCommMonoid Q]

namespace OnCell
section Extend
variable {X : Type*} [TopologicalSpace X] {D : Set X} {ρ : Set X → Q}

/-- Extend a rearrangement of D by the identity off D. -/
private def act (e : D ≃ₜ D) (x : X) :=
  if h : x ∈ D then (e ⟨x,h⟩).val else x

private theorem act_in (e : D ≃ₜ D) (x : D) : act e x.val = (e x).val := by
  simp [act,x.property]

private theorem act_off (e : D ≃ₜ D) {x : X} (hx : x ∉ D) : act e x = x := by
  simp [act,hx]

private theorem continuous_act (hd : IsClopen D) (e : D ≃ₜ D) : Continuous (act e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ D
  · have h : ContinuousOn (act e) D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp e.continuous).congr (fun y => (act_in e y).symm)
    exact h.continuousAt (hd.2.mem_nhds hx)
  have h : ContinuousOn (act e) Dᶜ := continuousOn_id.congr fun _ hy => act_off e hy
  exact h.continuousAt (hd.compl.2.mem_nhds hx)

private theorem act_left (e : D ≃ₜ D) : Function.LeftInverse (act e.symm) (act e) := by
  intro x
  by_cases hx : x ∈ D
  · rw [act_in e ⟨x,hx⟩,act_in,e.symm_apply_apply]
  rw [act_off e hx,act_off e.symm hx]

private def extend (hd : IsClopen D) (e : D ≃ₜ D) : X ≃ₜ X where
  toFun := act e
  invFun := act e.symm
  left_inv := act_left e
  right_inv := act_left e.symm
  continuous_toFun := continuous_act hd e
  continuous_invFun := continuous_act hd e.symm

/-- Preservation inside the cell extends to every clopen by splitting the
test set into its part inside the cell and its fixed part outside. -/
private theorem extend_preserves (hρ : ClopenValue ρ) (hd : IsClopen D) (e : D ≃ₜ D)
    (he : ∀ T, IsClopen T → value ρ D T = value ρ D (e '' T)) {U : Set X}
    (hu : IsClopen U) : ρ U = ρ (extend hd e '' U) := by
  have hi : IsClopen (extend hd e '' U) :=
    ⟨(extend hd e).isClosedMap _ hu.1,(extend hd e).isOpenMap _ hu.2⟩
  let T := (Subtype.val : D → X) ⁻¹' U
  have in₁ : Subtype.val '' T = U ∩ D := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.property⟩
    · exact fun h => ⟨⟨x,h.2⟩,h.1,rfl⟩
  have in₂ : Subtype.val '' (e '' T) = (extend hd e '' U) ∩ D := by
    ext x
    rw [Homeomorph.image_eq_preimage_symm (extend hd e)]
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨?_,(e z).property⟩
      change act e.symm (e z).val ∈ U
      rw [act_in,e.symm_apply_apply]
      exact hz
    · rintro ⟨hx,hxd⟩
      change act e.symm x ∈ U at hx
      rw [act_in e.symm ⟨x,hxd⟩] at hx
      exact ⟨⟨x,hxd⟩,⟨e.symm ⟨x,hxd⟩,hx,e.apply_symm_apply _⟩,rfl⟩
  have out : (extend hd e '' U) \ D = U \ D := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    change (act e.symm x ∈ U ∧ x ∉ D) ↔ (x ∈ U ∧ x ∉ D)
    by_cases hx : x ∈ D
    · simp [hx]
    · rw [act_off e.symm hx]
  have hm := he T (hu.preimage continuous_subtypeVal)
  unfold value at hm
  rw [in₁,in₂] at hm
  rw [← Pairing.partition hρ hu hd,← Pairing.partition hρ hi hd,out,hm]

/-- Conjugating a tag permutation by the cell chart preserves the original
value on the restricted space. -/
private theorem conjugate {R : Type*} [TopologicalSpace R] {n : ℕ} {δ : Set R → Q}
    (t : (R × Fin n) ≃ₜ D)
    (ht : ∀ U, IsClopen U → taggedValue δ U = value ρ D (t '' U))
    (p : (R × Fin n) ≃ₜ (R × Fin n))
    (hp : ∀ U, IsClopen U → taggedValue δ (p '' U) = taggedValue δ U)
    {U : Set D} (hu : IsClopen U) :
    value ρ D U = value ρ D ((t.symm.trans (p.trans t)) '' U) := by
  let S := t.symm '' U
  have hs : IsClopen S := ⟨t.symm.isClosedMap _ hu.1,t.symm.isOpenMap _ hu.2⟩
  have hps : IsClopen (p '' S) := ⟨p.isClosedMap _ hs.1,p.isOpenMap _ hs.2⟩
  have h₀ : t '' S = U := t.toEquiv.image_symm_image U
  have h₁ : (t.symm.trans (p.trans t)) '' U = t '' (p '' S) := by
    rw [Set.image_image,show S = t.symm '' U from rfl, Set.image_image]
    rfl
  rw [h₁,← ht _ hps,hp _ hs,ht _ hs,h₀]
end Extend

variable [T2Space V] [CompactSpace A] [ZeroDimensionalSpace A]

/-- Use the original matching to parameterize the target by the very same
tags as the source. A forbidden map rules out at most one tag in each row
and column over a reference point. -/
theorem of_tagged (hμ : ClopenValue μ) (ht : Tagged μ) : OnCell μ ν := by
  intro f D hd hne H
  let n := 2 * H.card + 1
  obtain ⟨R,hr,_,hρ,t,hchart⟩ := ht D hd hne n (Nat.succ_pos _)
  have : CompactSpace R := isCompact_iff_compactSpace.mp hr.1.isCompact
  let index := H.equivFin.symm
  let src (z : R × Fin n) : V := (t z).val.val
  let dst (z : R × Fin n) : V := (f.map (t z).val).val
  have cs : Continuous src := continuous_subtypeVal.comp
    (continuous_subtypeVal.comp t.continuous)
  have ct : Continuous dst := continuous_subtypeVal.comp
    (f.map.continuous.comp (continuous_subtypeVal.comp t.continuous))
  have si : Function.Injective src := Subtype.val_injective.comp
    (Subtype.val_injective.comp t.injective)
  have ti : Function.Injective dst := Subtype.val_injective.comp
    (f.map.injective.comp (Subtype.val_injective.comp t.injective))
  let bad (l : Fin H.card) (x : R) (i j : Fin n) : Prop :=
    (index l).val (src (x,i)) = dst (x,j)
  have closed (l : Fin H.card) (i j : Fin n) : IsClosed {x | bad l x i j} :=
    isClosed_eq ((index l).val.continuous.comp (cs.comp (continuous_id.prodMk continuous_const)))
      (ct.comp (continuous_id.prodMk continuous_const))
  have row (l : Fin H.card) (x : R) (i j k : Fin n)
      (h : bad l x i j) (g : bad l x i k) : j = k :=
    (Prod.mk.inj (ti (h.symm.trans g))).2
  have col (l : Fin H.card) (x : R) (j i k : Fin n)
      (h : bad l x i j) (g : bad l x k j) : i = k :=
    (Prod.mk.inj (si ((index l).val.injective (h.trans g.symm)))).2
  obtain ⟨p,hp,havoid,hpres⟩ := avoid_graphs (Nat.lt_succ_self (2*H.card)) hρ bad closed row col
  let e := t.symm.trans (p.trans t)
  have local_pres : ∀ U, IsClopen U → value μ D U = value μ D (e '' U) :=
    fun _ hu => conjugate t hchart p hpres hu
  have local_avoid (y : D) (r : V ≃ₜ V) (hr : r ∈ H) :
      r y.val.val ≠ (f.map (e y).val).val := by
    obtain ⟨⟨x,i⟩,rfl⟩ := t.surjective y
    obtain ⟨l,hl⟩ := index.surjective ⟨r,hr⟩
    have ht' := havoid l x i
    unfold bad at ht'
    rw [hl] at ht'
    have he : p (x,i) = (x,(p (x,i)).2) := Prod.ext (hp x i) rfl
    change r (src (x,i)) ≠ dst (p (t.symm (t (x,i))))
    rw [t.symm_apply_apply,he]
    exact ht'
  have preserve (U : Set A) (hu : IsClopen U) :
      μ U = ν ((extend hd e).trans f.map '' U) := by
    have hc : IsClopen (extend hd e '' U) :=
      ⟨(extend hd e).isClosedMap _ hu.1,(extend hd e).isOpenMap _ hu.2⟩
    have eq := (extend_preserves hμ hd e local_pres hu).trans (f.preserves _ hc)
    rw [Set.image_image] at eq
    exact eq
  refine ⟨⟨(extend hd e).trans f.map,preserve⟩,fun x hx => ?_,fun x hx r hr => ?_⟩
  · exact congrArg f.map (act_off e hx)
  · change r x.val ≠ (f.map (act e x)).val
    rw [act_in e ⟨x,hx⟩]
    exact local_avoid ⟨x,hx⟩ r hr

end OnCell

/-- The finite paired avoidance conclusion shared by Lemmas 4 and 8.
Only the source needs a tagged decomposition. -/
theorem localAvoidance_of_tagged [T2Space V] [CompactSpace A] [ZeroDimensionalSpace A]
    (hμ : ClopenValue μ) (ht : Tagged μ) : LocalAvoidance μ ν :=
  (OnCell.of_tagged hμ ht).localAvoidance

end Paper2.Graph.Named
