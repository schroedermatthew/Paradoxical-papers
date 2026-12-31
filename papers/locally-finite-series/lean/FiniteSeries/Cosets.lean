import FiniteSeries.Series
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # §2. The printed index sum and the bound at each term of the series -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

/-- Right coset representatives inside H, including one. -/
theorem right_reps (H P : Subgroup G) (f : (↑H : Set G).Finite) :
    ∃ A : Finset G, A.card ≤ P.relIndex H ∧ 1 ∈ A ∧
      (∀ a ∈ A, a ∈ H) ∧ ∀ a ∈ H, ∃ b ∈ A, a*b⁻¹ ∈ P := by
  let := f.fintype
  let B := P.subgroupOf H
  let _ : Fintype (H ⧸ B) := Fintype.ofFinite _
  let e : H ⧸ B := ↑(1 : H)
  let r (q : H ⧸ B) : H := if q = e then 1 else q.out
  have valid (q) : (↑(r q) : H ⧸ B) = q := by
    unfold r
    split
    · subst q; rfl
    exact QuotientGroup.out_eq' q
  let u (q) := ((r q)⁻¹ : H).val
  refine ⟨Finset.univ.image u,?_,?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  · exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,by simp [u,r]⟩
  · intro y hy
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
    exact ((r q)⁻¹).property
  intro a ha
  let g : H := ⟨a,ha⟩
  let q : H ⧸ B := ↑g⁻¹
  have t := QuotientGroup.eq.mp (show (↑g⁻¹ : H ⧸ B) = ↑(r q) from (valid q).symm)
  rw [inv_inv] at t
  exact ⟨_,Finset.mem_image_of_mem u (Finset.mem_univ q),by
    simpa only [u,Subgroup.coe_inv,Subgroup.coe_mul,inv_inv,g] using (Subgroup.mem_subgroupOf.mp t)⟩

def shifted (K : Subgroup G) (t : G) := K.map (MulAut.conj t).toMonoidHom

def budget (K N : Subgroup G) (T : Finset G) :=
  1 + ∑ t ∈ T, (K ⊔ N).relIndex (shifted K t)

theorem index_sum (K N : Subgroup G) [N.Normal] (f : (↑K : Set G).Finite) (T : Finset G) :
    ∃ W, Width K N T W ∧ W.card+1 ≤ budget K N T := by
  have fin (t) : (↑(shifted K t) : Set G).Finite := f.image _
  choose A a one sub reps using fun t => right_reps _ (K ⊔ N) (fin t)
  let W := T.biUnion fun t => (A t).image (· * t)
  have mem (t) (ht : t ∈ T) (b) (hb : b ∈ A t) : b*t ∈ W :=
    Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image_of_mem _ hb⟩
  refine ⟨W,⟨fun t ht => by simpa using mem t ht 1 (one t),?_⟩,?_⟩
  · intro w hw b hb
    obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    have c : t*b*t⁻¹ ∈ shifted K t := Subgroup.mem_map.mpr ⟨_,hb,rfl⟩
    obtain ⟨u,hu,e⟩ := reps t _ ((shifted K t).mul_mem (sub _ _ hv) c)
    rw [sup_comm] at e
    obtain ⟨n,hn,d,hd,eq⟩ := Subgroup.mem_sup_of_normal_left.mp e
    refine ⟨_,mem _ ht _ hu,d,hd,?_⟩
    rw [show v*t*b*(u*t)⁻¹*d⁻¹ = v*(t*b*t⁻¹)*u⁻¹*d⁻¹ by group,← eq,mul_inv_cancel_right]
    exact hn
  rw [budget,Nat.add_comm W.card]
  apply Nat.add_le_add_left
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
    Finset.card_image_le.trans (a t))

end Paint
open Paint
variable {Q : Type} [Group Q] {π : G →* Q}
variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
    {L : ι → Subgroup G}

/-- Lemma 3 with the index sum, at any term, including a limit. -/
theorem lemma3_index [StandardBorelSpace X] [MeasurableConstSMul G X]
    (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j))
    (T : Finset G) (sym : ∀ t ∈ T, t⁻¹ ∈ T) (i : ι)
    (K : Subgroup G) (f : (↑K : Set G).Finite) (k : K ≤ π.ker) :
    ∃ (c : X → ℕ) (H : Subgroup G), Measurable c ∧ (∀ x, c x < F (budget K (L i) T)) ∧
      (∀ a ∈ K, ∀ x, c (a • x) = c x) ∧ (↑H : Set G).Finite ∧ H ≤ π.ker ∧
      ∀ t ∈ T, ∀ x, c (t • x) = c x → ∃ a ∈ H, a • x = t • x := by
  have := s.norm i
  obtain ⟨W,w,c⟩ := index_sum K (L i) f T
  obtain ⟨v,H,d,b,h,_,l⟩ := lemma3 (X := X) loc s slow ⊤ T sym i K f le_top k W
    (fun _ _ => Subgroup.mem_top _) w
  refine ⟨v,H,d.1,fun x => (b x).trans_le ?_,d.2.1,h,l,d.2.2.1⟩
  unfold F
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c _)))

#print axioms lemma3_index

end FiniteSeries
