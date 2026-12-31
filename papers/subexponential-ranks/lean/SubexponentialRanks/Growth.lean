import SubexponentialRanks.Criterion
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # §§1 and 7. Extendible prefixes, counting distinct vertex sequences -/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace SubexponentialRanks
variable {X : Type} {R : X → X → Prop}

/-- Record exactly the first n+1 vertices of a ray. Different continuations
of the same prefix give one element of this set. -/
def prefixes (R : X → X → Prop) (A : Set X) (w : X → ℕ) (i n : ℕ) (x : X) :
    Set (Fin (n+1) → X) :=
  {v | ∃ z, z 0 = x ∧ Ray R z ∧ (∀ j, z j ∈ A ∧ w (z j) ≤ i) ∧ ∀ j, v j = z j.val}

def ends (R : X → X → Prop) (x : X) : ℕ → Set X
  | 0 => {x}
  | n+1 => ⋃ y ∈ ends R x n, {z | R y z}

theorem ends_finite [MeasurableSpace X] (G : LocallyFinite R) (x : X) (n : ℕ) :
    (ends R x n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ k ih => exact ih.biUnion (fun y _ => G.finite y)

theorem prefixes_finite [MeasurableSpace X] (G : LocallyFinite R)
    (A : Set X) (w : X → ℕ) (i n : ℕ) (x : X) : (prefixes R A w i n x).Finite := by
  apply (Set.Finite.pi' (t := fun j : Fin (n+1) => ends R x j.val)
    (fun j => ends_finite G _ _)).subset
  rintro v ⟨z,rfl,hz,_,e⟩ j
  rw [e]
  suffices ∀ k, z k ∈ ends R (z 0) k from this j.val
  intro k
  induction k with
  | zero => exact rfl
  | succ k ih => exact mem_iUnion₂.mpr ⟨z k,ih,hz k⟩

/-- The nonnegative normalized logarithms tend to zero. This avoids any
finite default value for the limsup of an unbounded real sequence. -/
def Slow (a : ℕ → ℕ) :=
  Tendsto (fun n => Real.logb 2 (1 + (a n : ℝ)) / n) atTop (𝓝 0)

def Pass (R : X → X → Prop) (A : Set X) (w : X → ℕ) (x : X) :=
  ∀ i : ℕ, 0 < i → Slow (fun n => (prefixes R A w i n x).ncard)

def InOneComponent (R : X → X → Prop) (A : Set X) :=
  ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun a b => R a b ∨ R b a) x y

def Tests [MeasurableSpace X] (R : X → X → Prop) :=
  ∃ w : ℕ → X → ℕ, (∀ i, Measurable (w i)) ∧
    ∀ A : Set X, A.Nonempty → InOneComponent R A → ∃ x ∈ A, ∃ j,
      Pass R A (w j) x ∨ Pass (flip R) A (w j) x

/-- An unbounded cost admits no extendible prefix at any finite cap. -/
theorem no_prefix [MeasurableSpace X] {w : X → ℕ} (h : Unbounded R w)
    (A : Set X) (i n : ℕ) (x : X) : prefixes R A w i n x = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro v ⟨z,_,ray,low,_⟩
  obtain ⟨k,hk⟩ := h.2 z ray i
  exact (low k).2.not_gt hk

/-- Theorem A(b) implies (c). The same cost works on every subset. -/
theorem theoremA_bc [MeasurableSpace X] (h : ∃ w, Unbounded R w) : Tests R := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun _ => w,fun _ => hw.1,?_⟩
  rintro A ⟨x,hx⟩ _
  refine ⟨x,hx,0,Or.inl ?_⟩
  intro i _
  simp only [Slow,no_prefix hw,ncard_empty,Nat.cast_zero,add_zero,Real.logb_one,zero_div]
  exact tendsto_const_nhds

/-- Theorem A. Both directions of the first equivalence and the
implication from either condition to a list of tests. -/
theorem theoremA_forward [MeasurableSpace X] [StandardBorelSpace X] (G : LocallyFinite R) :
    ((∃ u, Ranks R u) ↔ ∃ w, Unbounded R w) ∧ ((∃ u, Ranks R u) → Tests R) :=
  ⟨lemma1 G,fun h => theoremA_bc ((lemma1 G).mp h)⟩

theorem slow_of_le_one {a : ℕ → ℕ} (h : ∀ n, a n ≤ 1) : Slow a := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := Real.logb 2 2)).div_atTop tendsto_natCast_atTop_atTop)
  · intro n
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)
  · intro n
    have le : (a n : ℝ) ≤ 1 := by exact_mod_cast h n
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num)
      (by positivity) (by linarith)) (Nat.cast_nonneg _)

/-- Corollary 9, first case. No internal branching allows at most one prefix. -/
theorem pass_of_unique [MeasurableSpace X] (G : LocallyFinite R) (A : Set X)
    (unique : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R x z → y = z)
    (w : X → ℕ) (x : X) : Pass R A w x := by
  intro i _
  apply slow_of_le_one
  intro n
  apply (Set.ncard_le_one_iff (prefixes_finite G A w i n x)).mpr
  rintro a b ⟨u,rfl,h,hu,eu⟩ ⟨v,e,k,hv,ev⟩
  have eq (j) : u j = v j := by
    induction j with
    | zero => exact e.symm
    | succ j ih =>
      exact unique _ (hu j).1 _ (hu _).1 _ (hv _).1 (h j) (by rw [ih]; exact k j)
  exact funext fun j => (eu j).trans ((eq _).trans (ev j).symm)

end SubexponentialRanks
