import Paper7.TypeDisplay

/-! # Paper 7, §3.6. The Borel type monoid

Finite rearrangements compose by taking products of the two move sets.
A disjoint sum of rearrangements needs only their union. This gives a
well-defined addition on the quotient of finite labeled displays.
-/

noncomputable section
open Function Classical
namespace Paper7.Types

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]

namespace Related

theorem refl (G : Type) [Group G] [MulAction G X] (A : Display X) : Related G A A :=
  ⟨MeasurableEquiv.refl A.Y,{1},fun _ => ⟨1,Finset.mem_singleton_self _,one_smul G _⟩⟩

theorem symm {A B : Display X} (h : Related G A B) : Related G B A := by
  obtain ⟨e,S,h⟩ := h
  refine ⟨e.symm,S.image Inv.inv,fun y => ?_⟩
  obtain ⟨g,hg,he⟩ := h (e.symm y)
  rw [e.apply_symm_apply] at he
  exact ⟨g⁻¹,Finset.mem_image_of_mem _ hg,by rw [← he,inv_smul_smul]⟩

theorem trans {A B C : Display X} (h : Related G A B) (h' : Related G B C) :
    Related G A C := by
  obtain ⟨e,S,he⟩ := h
  obtain ⟨f,T,hf⟩ := h'
  refine ⟨e.trans f,(T ×ˢ S).image (fun p => p.1 * p.2),fun y => ?_⟩
  obtain ⟨g,hg,h₁⟩ := he y
  obtain ⟨k,hk,h₂⟩ := hf (e y)
  exact ⟨k*g,Finset.mem_image.mpr ⟨(k,g),Finset.mem_product.mpr ⟨hk,hg⟩,rfl⟩,
    by rw [mul_smul,h₁]; exact h₂⟩

theorem combine {A A' B B' : Display X} (h : Related G A A') (h' : Related G B B') :
    Related G (join A B) (join A' B') := by
  obtain ⟨e,S,he⟩ := h
  obtain ⟨f,T,hf⟩ := h'
  refine ⟨e.sumCongr f,S ∪ T,?_⟩
  rintro (y | z)
  · obtain ⟨g,hg,hy⟩ := he y
    exact ⟨g,Finset.mem_union_left _ hg,hy⟩
  · obtain ⟨g,hg,hz⟩ := hf z
    exact ⟨g,Finset.mem_union_right _ hg,hz⟩

end Related

def displaySetoid (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] :
    Setoid (Display X) where
  r := Related G
  iseqv := ⟨Related.refl G,Related.symm,Related.trans⟩

/-- Borel types use finite move sets, with arbitrary Borel pieces. -/
def BorelType (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] :=
  Quotient (displaySetoid G X)

def ofDisplay (G : Type) [Group G] [MulAction G X] (A : Display X) : BorelType G X :=
  Quotient.mk (displaySetoid G X) A

theorem eq_iff (G : Type) [Group G] [MulAction G X] (A B : Display X) :
    ofDisplay G A = ofDisplay G B ↔ Related G A B :=
  Quotient.eq (r := displaySetoid G X) (x := A) (y := B)

theorem represent (a : BorelType G X) : ∃ A, ofDisplay G A = a :=
  Quotient.exists_rep (s := displaySetoid G X) a

instance : Add (BorelType G X) where
  add := Quotient.map₂ (sa := displaySetoid G X) (sb := displaySetoid G X)
    (sc := displaySetoid G X) join (fun _ _ h _ _ k => Related.combine h k)

theorem add_eq (G : Type) [Group G] [MulAction G X] (A B : Display X) :
    ofDisplay G A + ofDisplay G B = ofDisplay G (join A B) := rfl

private def swap (A B : Display X) : (join A B).Y ≃ᵐ (join B A).Y where
  toEquiv := Equiv.sumComm A.Y B.Y
  measurable_toFun := measurable_fun_sum measurable_inr measurable_inl
  measurable_invFun := measurable_fun_sum measurable_inr measurable_inl

private def regroup (A B C : Display X) : (join (join A B) C).Y ≃ᵐ (join A (join B C)).Y where
  toEquiv := Equiv.sumAssoc A.Y B.Y C.Y
  measurable_toFun := by
    apply measurable_fun_sum
    · exact measurable_fun_sum measurable_inl (measurable_inr.comp measurable_inl)
    · exact measurable_inr.comp measurable_inr
  measurable_invFun := by
    apply measurable_fun_sum
    · exact measurable_inl.comp measurable_inl
    · exact measurable_fun_sum (measurable_inl.comp measurable_inr) measurable_inr

private theorem commute (a b : BorelType G X) : a + b = b + a := by
  obtain ⟨A,rfl⟩ := represent a
  obtain ⟨B,rfl⟩ := represent b
  rw [add_eq,add_eq,eq_iff]
  refine ⟨swap A B,{1},fun p => ⟨1,Finset.mem_singleton_self _,?_⟩⟩
  rw [one_smul]
  cases p <;> rfl

private theorem associate (a b c : BorelType G X) : a + b + c = a + (b + c) := by
  obtain ⟨A,rfl⟩ := represent a
  obtain ⟨B,rfl⟩ := represent b
  obtain ⟨C,rfl⟩ := represent c
  rw [add_eq,add_eq,add_eq,add_eq,eq_iff]
  refine ⟨regroup A B C,{1},fun p => ⟨1,Finset.mem_singleton_self _,?_⟩⟩
  rw [one_smul]
  rcases p with (a | b) | c <;> rfl

variable [StandardBorelSpace X]

instance : Zero (BorelType G X) where
  zero := ofDisplay G (copies X 0)

theorem zero_eq (G X : Type) [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] : (0 : BorelType G X) = ofDisplay G (copies X 0) := rfl

private def trim (A : Display X) : (join A (copies X 0)).Y ≃ᵐ A.Y where
  toEquiv := Equiv.sumEmpty A.Y (X × Fin 0)
  measurable_toFun := measurable_fun_sum measurable_id (measurable_of_empty (α := X × Fin 0) _)
  measurable_invFun := measurable_inl

private theorem discard (a : BorelType G X) : a + 0 = a := by
  obtain ⟨A,rfl⟩ := represent a
  rw [zero_eq,add_eq,eq_iff]
  refine ⟨trim A,{1},fun p => ⟨1,Finset.mem_singleton_self _,?_⟩⟩
  rw [one_smul]
  rcases p with y | ⟨_,i⟩
  · rfl
  · exact Fin.elim0 i

instance : AddCommMonoid (BorelType G X) where
  add_assoc := associate
  add_comm := commute
  add_zero := discard
  zero_add a := (commute 0 a).trans (discard a)
  nsmul := nsmulRec

end Paper7.Types
