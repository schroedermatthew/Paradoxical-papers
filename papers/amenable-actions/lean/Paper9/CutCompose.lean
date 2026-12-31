import Mathlib.Logic.Equiv.Fin.Basic
import Paper9.CutDefs

/-! Stack arithmetic and composition of charts. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B C : Set X} {I J L M : Type} {m n k l : ℕ}

def Packing.relabel (p : Packing G A B I J) (a : L ↪ I) (b : J ↪ M) :
    Packing G A B L M where
  step i x := ((p.step (a i) x).1,b (p.step (a i) x).2)
  lc i := (p.lc _).comp (fun z => (z.1,b z.2))
  into _ _ h := p.into _ _ h
  inj i j _ _ hx hy e f := by
    obtain ⟨h,t⟩ := p.inj _ _ _ _ hx hy (b.injective e) f
    exact ⟨a.injective h,t⟩

def Packing.stack (p : Packing G A B I J) (L : Type) : Packing G A B (L × I) (L × J) where
  step i x := ((p.step i.2 x).1,i.1,(p.step i.2 x).2)
  lc i := (p.lc _).comp (fun z => (z.1,i.1,z.2))
  into _ _ h := p.into _ _ h
  inj i j _ _ hx hy e f := by
    obtain ⟨h,t⟩ := p.inj i.2 j.2 _ _ hx hy (congrArg (fun z : L × J => z.2) e) f
    exact ⟨Prod.ext (congrArg (fun z : L × J => z.1) e) h,t⟩

theorem Fits.weaken (h : Fits G A B m n) (hl : k ≤ m) (hr : n ≤ l) : Fits G A B k l :=
  ⟨h.some.relabel (Fin.castLEEmb hl) (Fin.castLEEmb hr)⟩

theorem Fits.scale (h : Fits G A B m n) (k : ℕ) : Fits G A B (k*m) (k*n) :=
  ⟨(h.some.stack (Fin k)).relabel (finProdFinEquiv.symm.toEmbedding) finProdFinEquiv.toEmbedding⟩

variable [ContinuousConstSMul G X]

def Packing.trans (p : Packing G A B I J) (q : Packing G B C J L) :
    Packing G A C I L where
  step i x :=
    let t := p.step i x
    let u := q.step t.2 (t.1 • x)
    (u.1*t.1,u.2)
  lc i := by
    have h : IsLocallyConstant fun x => q.step (p.step i x).2 ((p.step i x).1 • x) :=
      branch ((p.lc i).comp Prod.snd)
        (f := fun j x => q.step j ((p.step i x).1 • x))
        (fun j => (q.lc j).comp_continuous (move ((p.lc i).comp Prod.fst)))
    exact (p.lc i).comp₂ h (fun t u => (u.1*t.1,u.2))
  into i x hx := by
    dsimp
    rw [mul_smul]
    exact q.into _ _ (p.into _ _ hx)
  inj i j x y hx hy e f := by
    dsimp at f
    rw [mul_smul,mul_smul] at f
    obtain ⟨a,b⟩ := q.inj _ _ _ _ (p.into i x hx) (p.into j y hy) e f
    exact p.inj _ _ _ _ hx hy a b

theorem Fits.trans (h : Fits G A B m n) (j : Fits G B C n k) : Fits G A C m k :=
  ⟨h.some.trans j.some⟩

end Paper9.Cut
