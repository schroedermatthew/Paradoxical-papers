import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Paper8.TowerFamilies

/-! §4.3. Passing to a finite-index subgroup preserves the tower bound.
Passing to the ambient group multiplies it by at most the index. -/

open Finset
namespace Paper8

variable {Q : Type} [Group Q] {p : ℕ}

private theorem coordinates (H : Subgroup Q) :
    ∃ (c : Q ⧸ H → Q) (d : Q → H),
      (∀ i, (↑(c i) : Q ⧸ H) = i) ∧
      ∀ x : Q, c (↑x) * (d x).val = x := by
  choose c hc using (QuotientGroup.mk_surjective (s := H))
  have h (x : Q) : (c (↑x))⁻¹ * x ∈ H := QuotientGroup.eq.mp (hc _)
  exact ⟨c,fun x => ⟨_,h x⟩,hc,fun x => mul_inv_cancel_left _ _⟩

/-- Restricting uses one extra translate of the test per coset. -/
theorem Towers.restrict_index (h : Towers Q p) (H : Subgroup Q) [H.FiniteIndex] :
    Towers H p := by
  classical
  let : Fintype (Q ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨c,d,_,decomp⟩ := coordinates H
  intro E
  let test (v : E × (Q ⧸ H)) := v.1.val.val * (c v.2)⁻¹
  obtain ⟨B,q,sep,cov⟩ := h (univ.image test)
  let k (i : Fin p) : Q ⧸ H := ↑(q i)⁻¹
  let u (i : Fin p) : H := (d (q i)⁻¹)⁻¹
  have hu (i : Fin p) : (u i).val = q i * c (k i) := by
    have he : c (k i) * (d (q i)⁻¹).val = (q i)⁻¹ := decomp _
    change (d (q i)⁻¹).val⁻¹ = _
    rw [inv_eq_iff_eq_inv, mul_inv_rev]
    conv_rhs => rw [← he, inv_mul_cancel_left]
  let A (i : Fin p) := {x : H | c (k i) * x.val ∈ B i}
  refine ⟨A,u,?_,?_⟩
  · intro e he f hf i j x hx y hy heq
    have hm (e : H) (he : e ∈ E) (i : Fin p) :
        e.val * (c (k i))⁻¹ ∈ univ.image test :=
      mem_image_of_mem test (mem_univ (⟨e,he⟩,k i))
    obtain ⟨h₁,h₂⟩ := sep _ (hm _ he i) _ (hm _ hf j) i j _ hx _ hy
      (by simp only [mul_assoc, inv_mul_cancel_left]; exact congrArg Subtype.val heq)
    subst j
    exact ⟨Subtype.ext (mul_right_cancel h₁),rfl⟩
  · intro z
    obtain ⟨i,x,hx,he⟩ := cov z.val
    refine ⟨i, (u i)⁻¹*z, ?_,mul_inv_cancel_left _ _⟩
    change c (k i) * ((u i).val⁻¹*z.val) ∈ B i
    rwa [hu, mul_inv_rev, ← he, mul_assoc (c (k i))⁻¹, inv_mul_cancel_left,
      mul_inv_cancel_left]

/-- Each coset uses its own family from (6). The disjointness of all
families recovers both the input label and the tower index. -/
theorem Towers.extend_index [Infinite Q] (H : Subgroup Q) [H.FiniteIndex]
    (h : Towers H p) : Towers Q (H.index * p) := by
  classical
  let : Fintype (Q ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let : Infinite H := by
    by_contra! hn
    let : Finite H := hn
    have hf : Finite Q := Finite.of_injective
      (Subgroup.groupEquivQuotientProdSubgroup (s := H)) (Equiv.injective _)
    exact not_finite Q
  obtain ⟨c,d,_,decomp⟩ := coordinates H
  intro E
  let I := (Q ⧸ H) × Fin p
  let idx : Fin (H.index * p) ≃ I :=
    (Fintype.equivFinOfCardEq (α := I) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_eq_nat_card, H.index_eq_card])).symm
  obtain ⟨B,q,sep,cov⟩ := h.families (E.image d) (Q ⧸ H)
  let A (i : Fin (H.index*p)) : Set Q := Subtype.val '' B (idx i)
  let u (i : Fin (H.index*p)) := c (idx i).1 * (q (idx i)).val
  refine ⟨A,u,?_,?_⟩
  · rintro e he f hf i j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    have heq : (↑e : Q ⧸ H) = ↑f :=
      (QuotientGroup.mk_mul_of_mem e x.property).symm.trans
        ((congrArg (fun a : Q => (↑a : Q ⧸ H)) hxy).trans
          (QuotientGroup.mk_mul_of_mem f y.property))
    have hsub : d e * x = d f * y := by
      apply Subtype.ext
      apply mul_left_cancel (a := c (↑f))
      change c (↑f) * ((d e).val * x.val) = c (↑f) * ((d f).val * y.val)
      rw [← mul_assoc, ← mul_assoc, decomp, ← heq, decomp]
      exact hxy
    obtain ⟨hi,hD⟩ := sep (idx i) (idx j) ⟨d e,mem_image_of_mem d he⟩
      ⟨d f,mem_image_of_mem d hf⟩ x y hx hy hsub
    have hd : d e = d f := congrArg Subtype.val hD
    exact ⟨(decomp e).symm.trans (by rw [heq,hd,decomp]),idx.injective hi⟩
  · intro z
    obtain ⟨i,hi⟩ := cov (↑z) (d z)
    let a : I := (↑z,i)
    refine ⟨idx.symm a, ((q a)⁻¹ * d z).val, ?_, ?_⟩
    · unfold A
      rw [idx.apply_symm_apply]
      exact ⟨_,hi,rfl⟩
    · unfold u
      rw [idx.apply_symm_apply]
      change c (↑z) * (q a).val * ((q a).val⁻¹ * (d z).val) = z
      rw [mul_assoc, mul_inv_cancel_left, decomp]

theorem towers_finiteIndex_iff [Infinite Q] (H : Subgroup Q) [H.FiniteIndex] :
    (∃ p : ℕ, 0 < p ∧ Towers Q p) ↔ ∃ p : ℕ, 0 < p ∧ Towers H p := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,h.restrict_index H⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨H.index * p, Nat.mul_pos (Nat.pos_of_ne_zero H.index_ne_zero) hp,
      Towers.extend_index H h⟩

end Paper8
