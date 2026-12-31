import Paper9.TypeSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Action.Defs

/-! §2.1. Quotient by bijective packings. Addition is disjoint union,
order is packing and scalar multiplication forms rows of copies. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B D E : Stack C}

variable (law : Law G C)

def equivRel : Setoid (Stack C) where
  r := Same G
  iseqv := ⟨Same.refl G,fun h => h.symm law,fun h k => h.trans k law⟩

/-- The type semigroup of the action. -/
def Monoid (law : Law G C) : Type 1 := Quotient (equivRel law)

def mk (A : Stack C) : Monoid law := Quotient.mk (equivRel law) A

theorem mk_eq : mk law A = mk law B ↔ Same G A B :=
  ⟨Quotient.exact,fun p => Quotient.sound (s := equivRel law) (a := A) (b := B) p⟩

instance : Add (Monoid law) where
  add := Quotient.lift₂ (s₁ := equivRel law) (s₂ := equivRel law)
    (fun A B => mk law (A.plus B)) fun _ _ _ _ p q =>
      (mk_eq law).mpr (Same.plus p q law)

theorem mk_add : mk law A + mk law B = mk law (A.plus B) := rfl

def none (C : Set X → Prop) : Stack C := ⟨Empty,∅,fun i => Empty.elim i⟩

instance : Zero (Monoid law) := ⟨mk law (none C)⟩

instance : AddCommMonoid (Monoid law) where
  nsmul := nsmulRec
  add_assoc x y z := by
    refine Quotient.inductionOn₃ (s₁ := equivRel law) (s₂ := equivRel law) (s₃ := equivRel law)
      x y z fun A B D => (mk_eq law (A := (A.plus B).plus D) (B := A.plus (B.plus D))).mpr ?_
    apply permute G (Equiv.sumAssoc A.I B.I D.I)
    rintro x ((i|j)|k) <;> exact Iff.rfl
  add_comm x y := by
    refine Quotient.inductionOn₂ (s₁ := equivRel law) (s₂ := equivRel law) x y fun A B =>
      (mk_eq law (A := A.plus B) (B := B.plus A)).mpr ?_
    apply permute G (Equiv.sumComm A.I B.I)
    rintro x (i|j) <;> exact Iff.rfl
  zero_add x := by
    refine Quotient.inductionOn (s := equivRel law) x fun A =>
      (mk_eq law (A := (none C).plus A) (B := A)).mpr ?_
    apply permute G (Equiv.emptySum Empty A.I)
    rintro x (i|j)
    · exact Empty.elim i
    exact Iff.rfl
  add_zero x := by
    refine Quotient.inductionOn (s := equivRel law) x fun A =>
      (mk_eq law (A := A.plus (none C)) (B := A)).mpr ?_
    apply permute G (Equiv.sumEmpty A.I Empty)
    rintro x (i|j)
    · exact Iff.rfl
    exact Empty.elim j

instance : LE (Monoid law) where
  le := Quotient.lift₂ (s₁ := equivRel law) (s₂ := equivRel law) (Into G)
    fun _ _ _ _ (p : Same G _ _) (q : Same G _ _) => propext
      ⟨fun r => ((p.symm law).into.trans r law).trans q.into law,
       fun r => (p.into.trans r law).trans (q.symm law).into law⟩

theorem mk_le : mk law A ≤ mk law B ↔ Into G A B := Iff.rfl

instance : Preorder (Monoid law) where
  le_refl x := Quotient.inductionOn (s := equivRel law) x fun A => (Same.refl G A).into
  le_trans x y z := Quotient.inductionOn₃ (s₁ := equivRel law) (s₂ := equivRel law)
    (s₃ := equivRel law) x y z fun _ _ _ p q => Into.trans p q law

/-- Addition repeats the original sheets once for every row. -/
def Stack.rows (A : Stack C) (n : ℕ) : Stack C where
  I := A.I × Fin n
  carrier := {x | (x.1,x.2.1) ∈ A.carrier}
  adm i := A.adm i.1

theorem mk_rows (A : Stack C) (n : ℕ) : n • mk law A = mk law (A.rows n) := by
  induction n with
  | zero =>
    rw [zero_smul]
    apply (mk_eq law (A := none C)).mpr
    apply permute G (Equiv.equivEmpty (A.I × Fin 0)).symm
    exact fun _ i => Empty.elim i
  | succ n ih =>
    rw [succ_nsmul,ih,mk_add]
    apply (mk_eq law).mpr
    let σ : (A.I × Fin n) ⊕ A.I ≃ A.I × Fin (n+1) :=
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodUnique A.I (Fin 1)).symm).trans
        (Equiv.prodSumDistrib A.I (Fin n) (Fin 1)).symm).trans
          (Equiv.prodCongr (Equiv.refl A.I) finSumFinEquiv)
    apply permute G σ
    rintro x (⟨i,j⟩|i) <;> exact Iff.rfl

end Paper9.Cut.Types
