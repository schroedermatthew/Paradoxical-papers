import FiniteSeries.Step

/-! # §4.2. Carrying relations between stages and taking the increasing tail intersections -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Hyperfiniteness of the entire orbit relation. -/
def Hyperfinite (G X : Type) [Group G] [MulAction G X] [MeasurableSpace X] :=
  ∃ F : ℕ → Part X, (∀ n x, {y | (F n).r x y}.Finite) ∧
    (∀ n x y, (F n).r x y → (F (n+1)).r x y) ∧
    ∀ x y, y ∈ MulAction.orbit G x ↔ ∃ n, (F n).r x y

/-- Consecutive decreases of a natural potential pay for all failures. The
bound on the partial sums leaves no failure after a largest one. -/
theorem finite_failures (p : ℕ → ℕ) (pass : ℕ → Prop) (k : ℕ)
    (h : ∀ n, k ≤ n → (if ¬ pass n then 1 else 0) + p (n+1) ≤ p n) :
    (∀ l, ∑ i ∈ Finset.range l, (if ¬ pass (k+i) then 1 else 0 : ℕ) ≤ p k) ∧
      ∃ m, ∀ n, m ≤ n → pass n := by
  let S (l : ℕ) := ∑ i ∈ Finset.range l, (if ¬ pass (k+i) then 1 else 0 : ℕ)
  have bound (l) : S l ≤ p k := by
    have e : S l + p (k+l) ≤ p k := by
      induction l with
      | zero => simp [S]
      | succ l ih =>
        have := h (k+l) (by omega)
        simp only [S,Finset.sum_range_succ,← Nat.add_assoc k] at ih ⊢
        omega
    omega
  refine ⟨bound,?_⟩
  obtain ⟨N,top⟩ : ∃ N, ∀ l, S l ≤ S N := by
    by_contra! more
    have large (v : ℕ) : ∃ l, v ≤ S l := by
      induction v with
      | zero => exact ⟨0,Nat.zero_le _⟩
      | succ v ih =>
        obtain ⟨l,hl⟩ := ih
        obtain ⟨j,hj⟩ := more l
        exact ⟨j,by omega⟩
    obtain ⟨l,hl⟩ := large (p k+1)
    have := bound l
    omega
  refine ⟨k+N,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  by_contra bad
  have up : S N ≤ S (N+i) := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right N i))
  have next : S (N+i+1) = S (N+i) + 1 := by
    simp only [S,Finset.sum_range_succ]
    rw [← Nat.add_assoc k,ite_eq_left bad]
  have := top (N+i+1)
  omega

/-- The intersection from k onwards is already finite at its first level. -/
theorem tails (F : ℕ → Part X) (fin : ∀ n x, {y | (F n).r x y}.Finite)
    (sub : ∀ n x y, (F n).r x y → y ∈ MulAction.orbit G x)
    (full : ∀ x y, y ∈ MulAction.orbit G x → ∃ k, ∀ n, k ≤ n → (F n).r x y) :
    Hyperfinite G X := by
  let P (k : ℕ) : Part X := {
    r := fun x y => ∀ n, k ≤ n → (F n).r x y
    iseqv := ⟨fun x n _ => (F n).refl x,
      fun h n e => (F n).symm (h n e),fun h g n e => (F n).trans (h n e) (g n e)⟩
    test := Measurable.forall fun n => measurable_const.imp (F n).test }
  exact ⟨P,fun k x => (fin k x).subset (fun _ h => h k le_rfl),
    fun _ _ _ h n l => h n (by omega),
    fun x y => ⟨full x y,fun ⟨k,h⟩ => sub k x y (h k le_rfl)⟩⟩

/-- The metrics decrease and together see every group element. -/
structure Sequence (G : Type) [Group G] where
  D : ℕ → Balls G
  inc : ∀ {n m}, n ≤ m → ∀ s, (D n).B s ⊆ (D m).B s
  full : ∀ g, ∃ n s, g ∈ (D n).B s

namespace Sequence
variable (S : Sequence G) (m : ℕ → ℕ)

structure Input (X : Type) [MulAction G X] [MeasurableSpace X] (n : ℕ) where
  R : Fin (m n) → Part X
  s : ℕ
  large : n ≤ s
  bound : ∀ i, (S.D n).Bounded (R i) s

variable [MeasurableEq X] [MeasurableConstSMul G X]
  (o : ∀ n, (S.D n).Overlap X (m n))

def start : S.Input m X 0 where
  R _ := ⟨⟨Eq,eq_equivalence⟩,measurable_fst.eq measurable_snd⟩
  s := 0
  large := le_rfl
  bound _ x _ e := by
    change x = _ at e
    exact e ▸ (S.D 0).refl _ x

include o in
theorem advance (n : ℕ) (I : S.Input m X n) :
    ∃ (F : Part X) (J : S.Input m X (n+1)), (∀ x, {y | F.r x y}.Finite) ∧
      (∀ x y, F.r x y → y ∈ MulAction.orbit G x) ∧
      ∀ x y, (S.D n).Near n x y → (if ¬ F.r x y then 1 else 0) + Balls.loss J.R x y ≤
        Balls.loss I.R x y := by
  obtain ⟨P,t,b,less⟩ := (S.D n).step (m (n+1)) I.s I.R (o n) I.bound
  let J : S.Input m X (n+1) := {
    R := fun i => P i.succ
    s := max (n+1) t
    large := le_max_left _ _
    bound := by
      intro i x y e
      obtain ⟨g,hg,rfl⟩ := b i.succ x y e
      exact ⟨_,(S.D _).mono (le_max_right _ _) (S.inc (Nat.le_succ n) t hg),rfl⟩ }
  refine ⟨P 0,J,?_,?_,?_⟩
  · exact fun x => (((S.D n).B t).finite_toSet.image (fun g => g • x)).subset
      (fun y h => b 0 x y h)
  · intro x y h
    obtain ⟨g,_,e⟩ := b 0 x y h
    exact ⟨g,e⟩
  · intro x y e
    have z := less x y (e.mono I.large)
    rw [Balls.split_loss] at z
    exact z

include o in
/-- §4, Theorem 2 from the uniform overlap conclusion for each finitely generated stage. -/
theorem hyperfinite : Hyperfinite G X := by
  let next := fun n I => (S.advance m o n I).choose_spec.choose
  let run : ∀ n, S.Input m X n :=
    Nat.rec (motive := fun n => S.Input m X n) (S.start m) next
  let F n := (S.advance m o n (run n)).choose
  have ok n := (S.advance m o n (run n)).choose_spec.choose_spec
  apply tails F (fun n => (ok n).1) (fun n => (ok n).2.1)
  rintro x _ ⟨g,rfl⟩
  obtain ⟨i,t,ht⟩ := S.full g
  apply (finite_failures (fun n => Balls.loss (run n).R x (g • x))
    (fun n => (F n).r x (g • x)) (max i t) ?_).2
  intro n hn
  exact (ok n).2.2 x _ ⟨g,(S.D n).mono (by omega : t ≤ n)
    (S.inc (by omega : i ≤ n) t ht),rfl⟩

end Sequence
end FiniteSeries
