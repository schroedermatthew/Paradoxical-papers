import Mathlib.Basic.Finite.Sum
import Paper7.SparseTopology
import Paper7.Spare

/-! # Paper 7, §§1.1 and 3.6. Finite labeled Borel sets

A presentation has a Borel point map and finitely many labels separating
equal points. Thus it is a Borel subset of finitely many copies of X.
A rearrangement is a Borel isomorphism moving points by a finite set
of group elements. Tags on the two sides may differ.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Types

structure Display (X : Type) [MeasurableSpace X] where
  Y : Type
  [m : MeasurableSpace Y]
  [sb : StandardBorelSpace Y]
  pt : Y → X
  mp : Measurable pt
  labels : ∃ (k : ℕ) (t : Y → Fin k), Measurable t ∧ Injective (fun y => (pt y,t y))

attribute [instance] Display.m Display.sb

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]

def Related (G : Type) [Group G] [MulAction G X] (A B : Display X) : Prop :=
  ∃ (e : A.Y ≃ᵐ B.Y) (s : Finset G), ∀ y, ∃ g ∈ s, g • A.pt y = B.pt (e y)

def copies (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (i : ℕ) : Display X where
  Y := X × Fin i
  pt := Prod.fst
  mp := measurable_fst
  labels := ⟨i,Prod.snd,measurable_snd,fun _ _ h => h⟩

private theorem standard_sum (A B : Type) [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B] : StandardBorelSpace (A ⊕ B) := by
  let := upgradeStandardBorel A
  let := upgradeStandardBorel B
  let : BorelSpace (A ⊕ B) := Sparse.borel_sum
  infer_instance

def join (A B : Display X) : Display X where
  Y := A.Y ⊕ B.Y
  sb := standard_sum _ _
  pt := Sum.elim A.pt B.pt
  mp := A.mp.sumElim B.mp
  labels := by
    obtain ⟨k,s,ms,injS⟩ := A.labels
    obtain ⟨l,t,mt,it⟩ := B.labels
    let v : A.Y ⊕ B.Y → Fin k ⊕ Fin l := Sum.map s t
    let : BorelSpace (Fin k ⊕ Fin l) := Sparse.borel_sum
    have mv : Measurable v :=
      measurable_fun_sum (measurable_inl.comp ms) (measurable_inr.comp mt)
    refine ⟨k+l,finSumFinEquiv ∘ v,(measurable_of_finite _).comp mv,?_⟩
    intro a b h
    have e : v a = v b := finSumFinEquiv.injective (congrArg Prod.snd h)
    have p := congrArg Prod.fst h
    cases a <;> cases b
    · exact congrArg Sum.inl (injS (Prod.ext p (Sum.inl.inj e)))
    · cases e
    · cases e
    · exact congrArg Sum.inr (it (Prod.ext p (Sum.inr.inj e)))

end Paper7.Types
