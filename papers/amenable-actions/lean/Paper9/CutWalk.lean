import Paper9.CutCompose

/-! §2.3. Augmenting walks, with lengths counted by backward edges. The old matching gives unique steps back from the right side. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

structure Match (G : Type) [Group G] [MulAction G X] (A B : Set X) where
  src : Set X
  op : IsClopen src
  sub : src ⊆ A
  f : X → G
  lc : IsLocallyConstant f
  into : ∀ x ∈ src, f x • x ∈ B
  inj : InjOn (fun x => f x • x) src

namespace Match
variable {T : Finset G} (M : Match G A B)

def taken (y : X) := ∃ x ∈ M.src, M.f x • x = y

def Edge (T : Finset G) (x y : X) := ∃ g ∈ T, g • x = y

inductive Reach (T : Finset G) : ℕ → X → Prop
  | start {x} (h : x ∈ A) (u : x ∉ M.src) : Reach T 0 x
  | step {k x z} (h : Reach T k x) (hm : z ∈ M.src)
      (e : Edge T x (M.f z • z)) : Reach T (k+1) z

def Clean (T : Finset G) (d : ℕ) :=
  ∀ ⦃k x y⦄, k < d → M.Reach T k x → Edge T x y → y ∈ B → M.taken y

/-- Points on both sides of an alternating path with d backward steps. -/
structure Path (T : Finset G) (d : ℕ) (a b : ℕ → X) : Prop where
  start : a 0 ∈ A ∧ a 0 ∉ M.src
  stop : ¬ M.taken (b d)
  fwd : ∀ i ≤ d, Edge T (a i) (b i) ∧ b i ∈ B
  back : ∀ i < d, a (i+1) ∈ M.src ∧ M.f (a (i+1)) • a (i+1) = b i

variable {M} {d : ℕ} {a b : ℕ → X}
namespace Path
variable (p : M.Path T d a b)
include p

lemma reach (i : ℕ) (h : i ≤ d) : M.Reach T i (a i) := by
  induction i with
  | zero => exact .start p.start.1 p.start.2
  | succ i ih =>
    exact .step (ih (by omega)) (p.back i h).1 ((p.back i h).2.symm ▸ (p.fwd i (by omega)).1)

lemma source (i : ℕ) (h : i ≤ d) : a i ∈ A := by
  cases i with
  | zero => exact p.start.1
  | succ i => exact M.sub (p.back i h).1

lemma minimal (hc : M.Clean T d) {i k : ℕ} (hi : i ≤ d)
    (h : M.Reach T k (a i)) : i ≤ k := by
  by_contra! bad
  have later (j : ℕ) (hij : i ≤ j) (hj : j ≤ d) :
      M.Reach T (k + (j-i)) (a j) := by
    induction j, hij using Nat.le_induction with
    | base => simpa using h
    | succ j hij ih =>
      rw [show k+(j+1-i) = k+(j-i)+1 by omega]
      exact .step (ih (by omega)) (p.back j hj).1
        ((p.back j hj).2.symm ▸ (p.fwd j (by omega)).1)
  exact p.stop (hc (k := k+(d-i)) (by omega) (later d hi le_rfl)
    (p.fwd d le_rfl).1 (p.fwd d le_rfl).2)

lemma minimalRight (hc : M.Clean T d) {i k : ℕ} (hi : i ≤ d)
    {z} (h : M.Reach T k z) (e : Edge T z (b i)) : i ≤ k := by
  by_cases lt : i < d
  · have t := p.minimal hc (i := i+1) lt (k := k+1)
      (.step h (p.back _ lt).1 ((p.back _ lt).2.symm ▸ e))
    omega
  have eq : i = d := by omega
  subst i
  exact le_of_not_gt fun hkd => p.stop (hc hkd h e (p.fwd _ hi).2)

end Path
end Match
end Paper9.Cut
