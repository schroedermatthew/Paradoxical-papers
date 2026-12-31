import Paper9.CutAlgebra
import Mathlib.Basic.Finite.Sum

/-! §2.1. Finite stacks and maps given by finitely many admissible
charts. A cover suffices since the maps agree on overlaps and successive
differences of admissible sets are admissible. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}

structure Stack (C : Set X → Prop) where
  I : Type
  [fin : Finite I]
  carrier : Set (X × I)
  adm : ∀ i, C {x | (x,i) ∈ carrier}

attribute [instance] Stack.fin

abbrev Stack.Pt (A : Stack C) := ↥(A.carrier)

variable {A B D : Stack C}

/-- A finite cover by charts. Each member lies in a single source
sheet and has a fixed motion and target sheet. -/
structure Cover (G : Type) [Group G] [MulAction G X] {A B : Stack C} (f : A.Pt → B.Pt) where
  K : Type
  [fin : Finite K]
  i : K → A.I
  j : K → B.I
  g : K → G
  U : K → Set X
  adm : ∀ k, C (U k)
  covers : ∀ a : A.Pt, ∃ k, a.val.2 = i k ∧ a.val.1 ∈ U k
  acts : ∀ k x, x ∈ U k → ∃ a : A.Pt, a.val = (x,i k) ∧ (f a).val = (g k • x, j k)

attribute [instance] Cover.fin

namespace Cover
variable {f : A.Pt → B.Pt} {h : B.Pt → D.Pt}

/-- Membership in a given piece determines the output. -/
theorem on_piece (p : Cover G f) (a : A.Pt) (k : p.K)
    (i : a.val.2 = p.i k) (x : a.val.1 ∈ p.U k) :
    (f a).val = (p.g k • a.val.1, p.j k) := by
  obtain ⟨b,e,r⟩ := p.acts _ _ x
  have : b = a := Subtype.ext (e.trans (Prod.ext rfl i.symm))
  rwa [this] at r

/-- A change of sheet by itself uses one identity chart per sheet. -/
def sheets (G : Type) [Group G] [MulAction G X] (f : A.Pt → B.Pt) (σ : A.I → B.I)
    (hf : ∀ a, (f a).val = (a.val.1,σ a.val.2)) : Cover G f where
  K := A.I
  i := id
  j := σ
  g := fun _ => 1
  U := fun i => {x | (x,i) ∈ A.carrier}
  adm := A.adm
  covers a := ⟨a.val.2,rfl,a.property⟩
  acts k x h := ⟨⟨(x,k),h⟩,rfl,by rw [hf,one_smul]⟩

/-- Composition cuts each piece by the pullbacks of the next pieces. -/
def comp (p : Cover G f) (q : Cover G h) (law : Law G C) : Cover G (h ∘ f) where
  K := {s : p.K × q.K // p.j s.1 = q.i s.2}
  i s := p.i s.val.1
  j s := q.j s.val.2
  g s := q.g s.val.2 * p.g s.val.1
  U s := p.U s.val.1 ∩ ((p.g s.val.1 • ·) ⁻¹' q.U s.val.2)
  adm s := law.inter (p.adm _) (law.shift _ (q.adm _))
  covers a := by
    obtain ⟨k,i,x⟩ := p.covers a
    obtain ⟨l,j,y⟩ := q.covers (f a)
    rw [p.on_piece a k i x] at j y
    exact ⟨⟨(k,l),j⟩,i,x,y⟩
  acts s x m := by
    obtain ⟨a,e,r⟩ := p.acts _ x m.1
    refine ⟨a,e,?_⟩
    change (h (f a)).val = _
    rw [q.on_piece (f a) s.val.2 (by rw [r]; exact s.property) (by rw [r]; exact m.2),
      r,mul_smul]

/-- Reverse a bijection by translating the domains and inverting
the motions. -/
def inverse {f : A.Pt ≃ B.Pt} (p : Cover G (⇑f)) (law : Law G C) :
    Cover G (⇑f.symm) where
  K := p.K
  i := p.j
  j := p.i
  g k := (p.g k)⁻¹
  U k := ((p.g k)⁻¹ • ·) ⁻¹' p.U k
  adm k := law.shift _ (p.adm k)
  covers b := by
    obtain ⟨k,i,x⟩ := p.covers (f.symm b)
    have e := p.on_piece (f.symm b) k i x
    rw [Equiv.apply_symm_apply] at e
    exact ⟨k,congrArg Prod.snd e,by rw [mem_preimage,e]; simpa using x⟩
  acts k x m := by
    obtain ⟨a,e,r⟩ := p.acts k ((p.g k)⁻¹ • x) m
    rw [smul_inv_smul] at r
    exact ⟨f a,r,by rw [Equiv.symm_apply_apply]; exact e⟩

end Cover
end Paper9.Cut.Types
