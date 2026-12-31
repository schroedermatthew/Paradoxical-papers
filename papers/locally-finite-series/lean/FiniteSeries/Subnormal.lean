import FiniteSeries.Mixed
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # §6.2. Torsion subgroups through a finite series and a torsion-free kernel -/

noncomputable section
namespace FiniteSeries.Rows
open Set
open scoped Classical Pointwise

variable {P C : Type} [Group P] [Group C]

/-- Each step is a subnormal inclusion with cyclic or finite quotient.
The witnessing map may also take values in a larger cyclic or finite group. -/
inductive SeriesStep (P : Type) [Group P] : Subgroup P → Prop
  | start : SeriesStep P ⊥
  | extend {K H : Subgroup P} {C : Type} [Group C]
      (prev : SeriesStep P K) (le : K ≤ H) (φ : H →* C)
      (ker : ∀ x : H, φ x = 1 ↔ x.val ∈ K)
      (condition : Finite C ∨ IsCyclic C) : SeriesStep P H

def Torsion (L : Subgroup P) := ∀ x ∈ L, IsOfFinOrder x

theorem push_order (f : P →* C) {x} (h : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  obtain ⟨n,p,e⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,by rw [← map_pow,e,map_one]⟩

theorem lift_order (L : Subgroup P) (x : L) (h : IsOfFinOrder x.val) : IsOfFinOrder x := by
  obtain ⟨n,p,e⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,Subtype.ext e⟩

theorem cyclic_torsion (L : Subgroup P) (tor : Torsion L)
    (cond : Finite P ∨ IsCyclic P) : (↑L : Set P).Finite := by
  rcases cond with f|c
  · exact Set.toFinite _
  obtain ⟨g,h⟩ := IsCyclic.exists_generator (α := L)
  let := (lift_order L g (tor _ g.property)).finite_zpowers
  exact Finite.of_injective (fun x : L => (⟨x,h x⟩ : Subgroup.zpowers g))
    (fun _ _ e => congrArg Subtype.val e)

theorem small_torsion (L : Subgroup P) (tor : Torsion L)
    {H : Subgroup P} (s : SeriesStep P H) :
    (↑L ∩ (↑H : Set P)).Finite := by
  induction s with
  | start => simp
  | @extend K H C _ _ _ φ ker cond ih =>
    let J := L.subgroupOf H
    have image : (φ '' (↑J : Set H)).Finite := by
      rw [← Subgroup.coe_map]
      apply cyclic_torsion _ _ cond
      rintro _ ⟨x,hx,rfl⟩
      exact push_order _ (lift_order H x (tor _ hx))
    have f : (↑J : Set H).Finite := by
      apply Set.Finite.of_finite_fibers φ image
      rintro _ ⟨x,hx,rfl⟩
      apply Set.Finite.of_injOn (f := fun y : H => y.val*x.val⁻¹) _
        (fun a _ b _ e => Subtype.ext (mul_right_cancel e)) ih
      rintro y ⟨hy,e⟩
      change φ y = φ x at e
      exact ⟨L.mul_mem hy (L.inv_mem hx),(ker (y*x⁻¹)).mp
        (by rw [map_mul,map_inv,e,mul_inv_cancel])⟩
    exact (f.image H.subtype).subset fun x h => ⟨⟨x,h.2⟩,h.1,rfl⟩

/-- This also covers a polycyclic-by-finite group by taking the identity map.
Neither a nilpotence assumption nor a Hirsch length bound is needed. -/
def OverSeries (P : Type) [Group P] :=
  ∃ (C : Type) (_ : Group C) (φ : P →* C),
    (∀ x, φ x = 1 → IsOfFinOrder x → x = 1) ∧ SeriesStep C ⊤

theorem small_over (L : Subgroup P) (tor : Torsion L) (s : OverSeries P) :
    (↑L : Set P).Finite := by
  obtain ⟨C,_,φ,h,r⟩ := s
  have t : Torsion (L.map φ) := by
    rintro _ ⟨x,hx,rfl⟩
    exact push_order _ (tor _ hx)
  apply Set.Finite.of_injOn (f := φ) _ _ (small_torsion _ t r)
  · exact fun x hx => ⟨⟨x,hx,rfl⟩,Subgroup.mem_top _⟩
  intro x hx y hy e
  exact mul_inv_eq_one.mp (h _ (by rw [map_mul,map_inv,e,mul_inv_cancel])
    (tor _ (L.mul_mem hx (L.inv_mem hy))))

theorem identity_over (s : SeriesStep P ⊤) : OverSeries P :=
  ⟨P,_,MonoidHom.id P,fun _ h _ => h,s⟩

end FiniteSeries.Rows
