import RandomFinitePartitions.Strict

/-! # §§1–2.1. From edge conditions to the metric formulation -/

open Set MeasureTheory OccasionalBounds
open scoped Classical
noncomputable section
namespace RandomFinitePartitions

private theorem ncard_biUnion {X Y : Type} {S : Set X} (s : S.Finite) (A : X → Set Y)
    (m : ℕ) (h : ∀ y ∈ S, (A y).ncard ≤ m) : (⋃ y ∈ S, A y).ncard ≤ S.ncard*m := by
  induction S, s using Set.Finite.induction_on with
  | empty => simp
  | @insert x S hn hs ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hn hs,add_mul,one_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h _ (mem_insert _ _))
      (ih fun y hy => h y (mem_insert_of_mem _ hy)))


variable {X : Type} [MeasurableSpace X] {E : Setoid X} {B : Geometry E} {R : X → X → Prop}

/-- The supplied Borel balls are graph balls. Splitting off the first
edge also allows the empty path at the center. -/
structure GraphBalls (B : Geometry E) (R : X → X → Prop) : Prop where
  edge : ∀ x y, R x y → y ∈ B.W 1 x
  split : ∀ n x y, y ∈ B.W (n+1) x → ∃ z, (z = x ∨ R x z) ∧ y ∈ B.W n z
  degree : ∃ D : ℕ, ∀ x, {y | R x y}.ncard ≤ D

theorem GraphBalls.uniform (G : GraphBalls B R) : UniformBalls B := by
  obtain ⟨D,d⟩ := G.degree
  intro r
  refine ⟨(D+1)^r,by positivity,?_⟩
  induction r with
  | zero =>
    intro x
    rw [pow_zero]
    exact (Set.ncard_le_one (B.finite _ _)).mpr fun y a z b =>
      (B.zero x y a).symm.trans (B.zero x z b)
  | succ n ih =>
    intro x
    have fin := ((B.finite 1 x).subset (show {y | R x y} ⊆ B.W 1 x from fun y => G.edge x y)).insert x
    have sub : B.W (n+1) x ⊆ ⋃ z ∈ insert x {y | R x y}, B.W n z := by
      intro y hy
      obtain ⟨z,h,e⟩ := G.split _ _ _ hy
      exact mem_iUnion₂.mpr ⟨z,h,e⟩
    rw [pow_succ']
    exact (Set.ncard_le_ncard sub (fin.biUnion fun z _ => B.finite n z)).trans
      ((ncard_biUnion fin (B.W n) _ (fun y _ => ih y)).trans
        (Nat.mul_le_mul_right _ ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (d x) 1))))

theorem GraphBalls.extend (G : GraphBalls B R) {d : X → X → ℝ} (refl : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) {δ : ℝ} (pos : 0 < δ)
    (e : ∀ x y, R x y → d x y ≤ δ) (r : ℕ) :
    ∀ x y, y ∈ B.W r x → d x y ≤ r * δ := by
  induction r with
  | zero =>
    intro x y h
    rw [← B.zero x y h,refl]
    simp
  | succ n ih =>
    intro x y h
    obtain ⟨z,a,b⟩ := G.split _ _ _ h
    have l : d x z ≤ δ := a.elim (fun h => by rw [h,refl]; exact pos.le) (e x z)
    rw [Nat.cast_succ]
    linarith [tri x z y,ih z y b]

def StrictEdges (E : Setoid X) (R : X → X → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Kernel E, ∀ x y, R x y → p.defect x y < ε

def EdgeEstimates (E : Setoid X) (R : X → X → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : Source) (J : Random E a.Ω),
    ∀ x y, R x y → J.sep a.μ x y ≤ ε

theorem strict_iff (G : GraphBalls B R) : StrictEdges E R ↔ UAmenable B := by
  constructor
  · intro h r hr ε he
    have t : 0 < (r : ℝ) := by exact_mod_cast hr
    have l := div_pos (half_pos he) t
    obtain ⟨p,hp⟩ := h _ l
    have refl (x) : p.defect x x = 0 := by simp [Kernel.defect]
    have tri (x y z) : p.defect x z ≤ p.defect x y + p.defect y z := by
      unfold Kernel.defect
      rw [← (p.summable x y).tsum_add (p.summable y z)]
      exact (p.summable x z).tsum_le_tsum (fun i => abs_sub_le _ _ _)
        ((p.summable x y).add (p.summable y z))
    refine ⟨p,fun x y hy => (G.extend refl tri l (fun u v a => (hp u v a).le) r x y hy).trans_lt ?_⟩
    rw [mul_div_cancel₀ _ t.ne']
    linarith
  · intro h ε he
    obtain ⟨p,hp⟩ := h 1 (by decide) ε he
    exact ⟨p,fun x y a => hp x y (G.edge x y a)⟩

theorem edge_iff (G : GraphBalls B R) : EdgeEstimates E R ↔ PairEstimates B := by
  constructor
  · intro h r hr ε he
    have t : 0 < (r : ℝ) := by exact_mod_cast hr
    have l := div_pos he t
    obtain ⟨a,J,hJ⟩ := h _ l
    have refl (x) : J.sep a.μ x x = 0 := by
      have no : J.cut x x = ∅ := eq_empty_of_forall_notMem fun w k => k ((J.part w).refl x)
      rw [Random.sep,no,measureReal_empty]
    have tri (x y z) : J.sep a.μ x z ≤ J.sep a.μ x y + J.sep a.μ y z := by
      have sub : J.cut x z ⊆ J.cut x y ∪ J.cut y z := by
        intro ω k
        by_cases hxy : (J.part ω).r x y
        · exact .inr fun hyz => k ((J.part ω).trans hxy hyz)
        exact .inl hxy
      exact (measureReal_mono sub).trans (measureReal_union_le _ _)
    refine ⟨a,J,fun x y hy => (G.extend refl tri l hJ r x y hy).trans ?_⟩
    rw [mul_div_cancel₀ _ t.ne']
  · intro h ε he
    obtain ⟨a,J,hJ⟩ := h 1 (by decide) ε he
    exact ⟨a,J,fun x y e => hJ x y (G.edge x y e)⟩

theorem graph_23 (G : GraphBalls B R) : EdgeEstimates E R ↔ IncreasingBalls B :=
  (edge_iff G).trans ⟨theoremA_23 G.uniform,theoremA_32⟩

theorem graph_21 [StandardBorelSpace X] (G : GraphBalls B R) (h : EdgeEstimates E R) :
    StrictEdges E R := (strict_iff G).mpr (theoremA_21 ((edge_iff G).mp h))

theorem graph_theoremA [StandardBorelSpace X] (G : GraphBalls B R) (s : Sampling B) :
    (StrictEdges E R ↔ EdgeEstimates E R) ∧ (EdgeEstimates E R ↔ IncreasingBalls B) :=
  ⟨(strict_iff G).trans ((theoremA G.uniform s).1.trans (edge_iff G).symm),graph_23 G⟩

#print axioms graph_23
#print axioms graph_21
#print axioms graph_theoremA

end RandomFinitePartitions
