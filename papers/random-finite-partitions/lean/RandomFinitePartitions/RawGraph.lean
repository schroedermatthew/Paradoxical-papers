import RandomFinitePartitions.Results
import Paper1.Involutions

/-! # §§1–2.1. From Borel adjacency to the path metric and its component relation -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Adjacency

variable {X : Type}
def path (R : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, (z = x ∨ R x z) ∧ path R n z y

variable {R : X → X → Prop} {n m : ℕ} {x y z : X}

theorem stay (R : X → X → Prop) (n : ℕ) (x : X) : path R n x x := by
  induction n with
  | zero => exact rfl
  | succ n h => exact ⟨x,.inl rfl,h⟩

theorem edge (h : R x y) : path R 1 x y := ⟨y,.inr h,rfl⟩

theorem append (a : path R n x y) (b : path R m y z) : path R (n+m) x z := by
  induction n generalizing x with
  | zero =>
    rw [path] at a
    rwa [zero_add,a]
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨w,f,p⟩ := a
    exact ⟨w,f,ih p⟩

theorem mono (l : n ≤ m) (a : path R n x y) : path R m x y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact append a (stay _ _ _)

theorem reverse (sym : ∀ x y, R x y → R y x) (a : path R n x y) : path R n y x := by
  induction n generalizing x with
  | zero => exact Eq.symm a
  | succ n ih =>
    obtain ⟨w,f,p⟩ := a
    apply append (ih p)
    rcases f with rfl|h
    · exact stay _ _ _
    · exact edge (sym _ _ h)

variable [MeasurableSpace X]
structure Graph (R : X → X → Prop) : Prop where
  symmetric : ∀ x y, R x y → R y x
  test : Measurable fun t : X × X => R t.1 t.2
  finite : ∀ x, {y | R x y}.Finite
  degree : ∃ D : ℕ, ∀ x, {y | R x y}.ncard ≤ D

namespace Graph
variable (g : Graph R)
def component : Setoid X where
  r x y := ∃ n, path R n x y
  iseqv := ⟨fun _ => ⟨0,stay _ _ _⟩,fun ⟨n,p⟩ => ⟨n,reverse g.symmetric p⟩,
    fun ⟨n,p⟩ ⟨m,q⟩ => ⟨n+m,append p q⟩⟩

include g in
theorem ball_finite (n) (x : X) : {y | path R n x y}.Finite := by
  induction n generalizing x with
  | zero => exact (finite_singleton x).subset (fun _ h => Eq.symm h)
  | succ n ih =>
    refine (((g.finite x).insert x).biUnion (fun y _ => ih y)).subset ?_
    rintro y ⟨z,h,k⟩
    exact mem_biUnion h k

variable [StandardBorelSpace X]

include g in
theorem ball_test (n : ℕ) : Measurable fun t : X × X => path R n t.1 t.2 := by
  obtain ⟨F,mF,c,u⟩ := Paper1.exists_partial_functions g.test.setOf g.finite
  let f i := Paper1.swapAlong (F i)
  have mf (i) : Measurable (f i) := Paper1.measurable_swapAlong (mF i) (u i)
  induction n with
  | zero => exact measurable_fst.eq measurable_snd
  | succ n ih =>
    have eq (x y : X) : path R (n+1) x y ↔ path R n x y ∨
        ∃ i, R x (f i x) ∧ path R n (f i x) y := by
      constructor
      · rintro ⟨z,rfl|e,p⟩
        · exact .inl p
        have mem : (x,z) ∈ ⋃ i, F i := by rw [c]; exact e
        obtain ⟨i,hi⟩ := mem_iUnion.mp mem
        exact .inr ⟨i,by rw [show f i x = z from Paper1.swapAlong_eq (u i) hi]; exact ⟨e,p⟩⟩
      · rintro (a|⟨i,b,p⟩)
        · exact ⟨_,.inl rfl,a⟩
        · exact ⟨_,.inr b,p⟩
    simp_rw [eq]
    exact ih.or (Measurable.exists fun i =>
      (g.test.comp (measurable_fst.prodMk ((mf i).comp measurable_fst))).and
      (ih.comp (((mf i).comp measurable_fst).prodMk measurable_snd)))

def metric : Geometry g.component where
  W n x := {y | path R n x y}
  finite := g.ball_finite
  borel := g.ball_test
  sub n _ _ h := ⟨n,h⟩
  large _ _ h := by
    obtain ⟨n,p⟩ := h
    exact (eventually_ge_atTop n).mono (fun _ l => mono l p)
  self := stay R
  zero _ _ h := h
  symm h := reverse g.symmetric h
  mono l h := mono l h
  triangle h k := append h k

theorem balls : GraphBalls g.metric R := ⟨fun _ _ h => edge h,fun _ _ _ h => h,g.degree⟩

theorem theoremA :
    (StrictEdges g.component R ↔ EdgeEstimates g.component R) ∧
    (EdgeEstimates g.component R ↔ IncreasingBalls g.metric) :=
  Results.graphA g.balls

theorem corollary2 [Nonempty X] :
    Fixed.UniformAmenable g.metric ↔ StrictEdges g.component R ∧ Fixed.PropertyA g.metric :=
  Results.corollary2 g.balls

#print axioms theoremA
#print axioms corollary2

end Graph
end RandomFinitePartitions.Adjacency
