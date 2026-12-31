import Mathlib.Basic.Countable.Basic
import Paper2.ConeChain

/-!
Bookkeeping for adjoining roots and refinements. Row i enumerates the
whole cone at stage i. Subsequent maps carry each entry of this row
forward. Stage pair(i,j) processes request j on row i.
-/
noncomputable section
open Classical
namespace Paper2.Ambient

abbrev Request := (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ)

def request : ℕ → Request := (exists_surjective_nat Request).choose

def Solved {M : Type} [AddCommMonoid M] (a : ℕ → M) : Request → Prop
  | .inl (i,j,k,l) => a i + a j = a k + a l →
      ∃ w x y z : M, w + x = a i ∧ y + z = a j ∧ w + y = a k ∧ x + z = a l
  | .inr (i,k) => 0 < k → ∀ j l, a j + a i = a l + a i →
      ∃ u : M, k • u = a i ∧ a j + u = a l + u

theorem Solved.map {M N : Type} [AddCommMonoid M] [AddCommMonoid N] {a : ℕ → M}
    {r : Request} (h : Solved a r) (f : M →+ N) (hf : Function.Injective f) :
    Solved (f ∘ a) r := by
  rcases r with ⟨i,j,k,l⟩ | ⟨i,k⟩
  · intro e
    obtain ⟨w,x,y,z,hw,hx,hy,hz⟩ := h (hf (by simpa using e))
    exact ⟨f w,f x,f y,f z,by simp [← map_add,hw,hx,hy,hz]⟩
  · intro hk j l e
    obtain ⟨u,hu,he⟩ := h hk j l (hf (by simpa using e))
    exact ⟨f u,by simp [← map_nsmul,← map_add,hu,he]⟩

def CanStep : Prop :=
  ∀ (C : Cone) (a : ℕ → C.M) (r : Request),
    ∃ (D : Cone) (f : C.M →+ D.M), Function.Injective f ∧ Solved (f ∘ a) r

structure Stage where
  C : Cone
  row : ℕ → ℕ → C.M

def enumerate (C : Cone) : ℕ → C.M := (exists_surjective_nat C.M).choose

def start (C : Cone) : Stage := ⟨C,fun _ => enumerate C⟩

theorem schedule (H : CanStep) (C : Cone) :
    ∃ (S : Chain) (e : C.M →+ S.Obj 0) (a : ∀ n, ℕ → ℕ → S.Obj n),
      Function.Injective e ∧ (∀ n, Function.Surjective (a n n)) ∧
      (∀ n i, i ≤ n → ∀ j, a (n+1) i j = S.step n (a n i j)) ∧
      ∀ n, Solved (S.step n ∘ a n (Nat.unpair n).1) (request (Nat.unpair n).2) := by
  choose next f inj sol using H
  let D (n : ℕ) (s : Stage) :=
    next s.C (s.row (Nat.unpair n).1) (request (Nat.unpair n).2)
  let g (n : ℕ) (s : Stage) : s.C.M →+ (D n s).M :=
    f s.C (s.row (Nat.unpair n).1) (request (Nat.unpair n).2)
  let u : ℕ → Stage := Nat.rec (start C) (fun n s =>
    ⟨D n s,fun i => if i = n+1 then enumerate (D n s) else g n s ∘ s.row i⟩)
  let S : Chain := {
    C := fun n => (u n).C
    step := fun n => g n (u n)
    inj := fun n => inj _ _ _
  }
  refine ⟨S,AddMonoidHom.id _,fun n => (u n).row,fun _ _ e => e,?_,?_,
    fun n => sol _ _ _⟩
  · rintro (_|n)
    · exact (exists_surjective_nat C.M).choose_spec
    · change Function.Surjective (if n+1 = n+1 then enumerate (D n (u n))
        else g n (u n) ∘ (u n).row (n+1))
      rw [ite_eq_left rfl]
      exact (exists_surjective_nat _).choose_spec
  · intro n i hi j
    change (if i = n+1 then enumerate (D n (u n)) else g n (u n) ∘ (u n).row i) j = _
    rw [ite_eq_right (by omega)]
    rfl

/-- The limit is countable. Its elements come from the enumerated rows of
the construction in §10.1. Paper 5, §3.3 uses this cone directly. -/
theorem countable_ambient (H : CanStep) (C : Cone) :
    ∃ (M : Type) (_ : AddCommMonoid M) (_ : Countable M), (∀ a b : M, a+b=0 → a=0 ∧ b=0) ∧
      (∀ a b c d : M, a+b=c+d → ∃ w x y z : M, w+x=a ∧ y+z=b ∧ w+y=c ∧ x+z=d) ∧
      (∀ a : M, ∀ k : ℕ, 0 < k → ∀ x y : M, x+a = y+a →
        ∃ u : M, k • u = a ∧ x+u = y+u) ∧
      ∃ f : C.M →+ M, Function.Injective f := by
  obtain ⟨S,e,a,ei,onto,coh,sol⟩ := schedule H C
  have stay (i n : ℕ) (h : i ≤ n) (j : ℕ) :
      S.inc n (a n i j) = S.inc i (a i i j) := by
    induction h with
    | refl => rfl
    | @step n hn ih => rw [coh n i hn,S.inc_step,ih]
  have all (i : ℕ) (r : Request) : Solved (S.inc i ∘ a i i) r := by
    obtain ⟨j,hj⟩ := (exists_surjective_nat Request).choose_spec r
    let n := Nat.pair i j
    have hh := (sol n).map (S.inc (n+1)) (S.injective _)
    have eq : Nat.unpair n = (i,j) := Nat.unpair_pair i j
    rw [eq] at hh
    change Solved (S.inc (n+1) ∘ (S.step n ∘ a n i)) (request j) at hh
    have he : S.inc (n+1) ∘ (S.step n ∘ a n i) = S.inc i ∘ a i i := by
      funext l
      simp only [Function.comp_apply,S.inc_step,stay i n (Nat.left_le_pair i j)]
    rw [he,show request j = r from hj] at hh
    exact hh
  let enum : ℕ × ℕ → S.Lim := fun ij => S.inc ij.1 (a ij.1 ij.1 ij.2)
  have covers : Function.Surjective enum := by
    intro x
    obtain ⟨i,u,_,hu,_⟩ := S.pair x x
    obtain ⟨j,rfl⟩ := onto i u
    exact ⟨(i,j),hu.symm⟩
  refine ⟨S.Lim,inferInstance,covers.countable,S.conical,?_,?_,(S.inc 0).comp e,(S.injective 0).comp ei⟩
  · intro x y z t
    obtain ⟨i,u,v,w,r,rfl,rfl,rfl,rfl⟩ := S.four x y z t
    obtain ⟨j,rfl⟩ := onto i u
    obtain ⟨k,rfl⟩ := onto i v
    obtain ⟨l,rfl⟩ := onto i w
    obtain ⟨m,rfl⟩ := onto i r
    exact all i (.inl (j,k,l,m))
  · intro x k hk y z
    obtain ⟨i,u,v,w,_,rfl,rfl,rfl,_⟩ := S.four x y z x
    obtain ⟨j,rfl⟩ := onto i u
    obtain ⟨l,rfl⟩ := onto i v
    obtain ⟨m,rfl⟩ := onto i w
    exact all i (.inr (j,k)) hk l m

end Paper2.Ambient
