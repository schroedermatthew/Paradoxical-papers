import Paper9.TypeMonoid

/-! §2.1. The algebraic preorder is exactly packing. Each target sheet
receives finitely many translated pieces and their admissible complement
gives the extra summand. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B D E : Stack C}

variable (law : Law G C)

include law in
/-- Image of a chart family in a fixed target sheet. -/
theorem image_admissible {f : A.Pt → B.Pt} (p : Cover G f) (j : B.I) :
    C {y | ∃ a, (f a).val = (y,j)} := by
  let := Fintype.ofFinite p.K
  let W (k : p.K) : Set X := if p.j k = j then ((p.g k)⁻¹ • ·) ⁻¹' p.U k else ∅
  have e : {y | ∃ a, (f a).val = (y,j)} = ⋃ k ∈ Finset.univ, W k := by
    ext y
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨k,i,x⟩ := p.covers a
      rw [p.on_piece a k i x] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact mem_iUnion₂.mpr ⟨k,Finset.mem_univ _,by simp [W,x]⟩
    intro h
    obtain ⟨k,_,m⟩ := mem_iUnion₂.mp h
    by_cases t : p.j k = j
    · rw [show W k = _ from ite_eq_left t] at m
      obtain ⟨a,_,d⟩ := p.acts k ((p.g k)⁻¹ • y) m
      exact ⟨a,by rw [d,smul_inv_smul,t]⟩
    simp [W,t] at m
  rw [e]
  apply law.someOf
  intro k
  unfold W
  split
  · exact law.shift _ (p.adm _)
  simpa using law.compl law.all

include law in
/-- The image and its complement partition the target. -/
theorem remainder (p : Into G A B) : ∃ D, Same G (A.plus D) B := by
  obtain ⟨f,inj,⟨r⟩⟩ := p
  let D : Stack C := {
    I := B.I
    carrier := {b | b ∈ B.carrier ∧ ¬∃ a, (f a).val = b}
    adm := fun j => law.inter (B.adm j) (law.compl (image_admissible law r j)) }
  let g (d : D.Pt) : B.Pt := ⟨d.val,d.property.1⟩
  refine ⟨D, Stack.glue r (Cover.sheets G g id (fun _ => rfl)) inj ?_ ?_ ?_⟩
  · exact fun _ _ e => Subtype.ext (congrArg (fun b : B.Pt => b.val) e)
  · exact fun a d e => d.property.2 ⟨a,congrArg Subtype.val e⟩
  intro b
  by_cases h : ∃ a, (f a).val = b.val
  · obtain ⟨a,e⟩ := h
    exact Or.inl ⟨a,Subtype.ext e⟩
  exact Or.inr ⟨⟨b.val,b.property,h⟩,rfl⟩

/-- On the quotient, comparison means that the right hand side is
obtained by adding a type to the left hand side. -/
theorem le_iff_add (a b : Monoid law) : a ≤ b ↔ ∃ d, a + d = b := by
  refine Quotient.inductionOn₂ (s₁ := equivRel law) (s₂ := equivRel law) a b fun A B => ?_
  change mk law A ≤ mk law B ↔ ∃ d, mk law A + d = mk law B
  constructor
  · intro p
    obtain ⟨D,h⟩ := remainder law ((mk_le law).mp p)
    exact ⟨mk law D,(mk_eq law).mpr h⟩
  rintro ⟨d,e⟩
  rw [← e]
  refine Quotient.inductionOn (s := equivRel law) d fun D => ?_
  exact (mk_le law (B := A.plus D)).mpr ⟨Stack.left D,Stack.left_inj _ _,
    ⟨Cover.sheets G _ Sum.inl (fun _ => rfl)⟩⟩

/-- Adding a type preserves packing. -/
theorem add_mono {a b : Monoid law} (h : a ≤ b) (c : Monoid law) : a + c ≤ b + c := by
  obtain ⟨d,rfl⟩ := (le_iff_add law _ _).mp h
  exact (le_iff_add law _ _).mpr ⟨d,add_right_comm _ _ _⟩

end Paper9.Cut.Types
