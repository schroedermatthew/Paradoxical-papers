import SparseErrors.Borel

/-! Section 3. From the single-set enlargement of Lemma 2 to all the finite
    stages in (4). The move bounds are computed separately from the action. -/

namespace SparseErrors
open scoped Classical Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Declaring extra allowed moves does not change any entry of a transfer. -/
theorem BorelTransfer.widen {L K : Finset G} {C A : Set X} {h : ℕ} {m : X → X → ℝ}
    (t : BorelTransfer L C A h m) (hs : L ⊆ K) : BorelTransfer K C A h m := by
  refine ⟨⟨t.positive, t.subset, t.nonneg, ?_, ?_, ?_⟩, t.measurable, t.rational⟩
  · intro x y hxy
    obtain ⟨hx, hy, g, hg, he⟩ := t.support x y hxy
    exact ⟨hx, hy, g, hs hg, he⟩
  · intro x
    refine Eq.trans (Eq.symm (Finset.sum_subset (Finset.image_subset_image hs) ?_)) (t.row x)
    intro y _ hy
    by_contra hn
    exact hy (Finset.mem_image.mpr (t.support x y hn).2.2)
  · intro y
    refine le_trans (le_of_eq (Eq.symm (Finset.sum_subset
      (Finset.image_subset_image hs) ?_))) (t.col y)
    intro x _ hx
    by_contra hn
    obtain ⟨g, hg, he⟩ := (t.support x y hn).2.2
    exact hx (Finset.mem_image.mpr ⟨g, hg, inv_smul_eq_iff.mpr he.symm⟩)

/-- Input and output relations of Lemma 2. The displacement bound implies
    both finiteness of classes and containment in the orbit relation. -/
structure Approximation (X : Type*) [MulAction G X] [MeasurableSpace X] (D : Finset G) where
  rel : X → X → Prop
  eqv : Equivalence rel
  borel : BorelRel rel
  moves : ∀ x y, rel x y → ∃ g ∈ D, g • x = y
  one : 1 ∈ D
  symm : ∀ g ∈ D, g⁻¹ ∈ D

/-- Both outputs depend only on D, T and h for a fixed group. -/
structure Bounds (G : Type*) where
  displacement : Finset G → Finset G → ℕ → Finset G
  moves : Finset G → Finset G → ℕ → Finset G

/-- Unproved input of the reduction, exactly the single-set enlargement used
    in Section 3 with symmetric displacement sets containing the identity. -/
def Enlargement (q : Bounds G) (X : Type*) [MulAction G X] [MeasurableSpace X] : Prop :=
  ∀ (D : Finset G) (r : Approximation X D) (A : Set X), MeasurableSet A →
    ∀ T : Finset G, 1 ∈ T → ∀ h : ℕ, 0 < h →
      ∃ s : Approximation X (q.displacement D T h),
        (∀ x y, r.rel x y → s.rel x y) ∧
        ∃ m, BorelTransfer (q.moves D T h) (A ∩ errors s.rel T) A h m

namespace Bounds
variable (q : Bounds G)

/-- Displacement after k sets of one round. -/
noncomputable def after (D T : Finset G) (h : ℕ) : ℕ → Finset G
  | 0 => D
  | k + 1 => q.displacement (after D T h k) T h

/-- Union of the move sets used through the first k steps, including one. -/
noncomputable def used (D T : Finset G) (h : ℕ) : ℕ → Finset G
  | 0 => {1}
  | k + 1 => used D T h k ∪ q.moves (q.after D T h k) T h

theorem one_used (D T : Finset G) (h k : ℕ) : 1 ∈ q.used D T h k := by
  induction k with
  | zero => exact Finset.mem_singleton_self _
  | succ k ih => exact Finset.mem_union_left _ ih

/-- The (n+1)-st round handles the sets with indices 0 through n+1. -/
noncomputable def D (T : ℕ → Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => q.after (D T n) (T (n + 1)) (n + 1) (n + 2)

noncomputable def L (T : ℕ → Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => q.used (q.D T n) (T (n + 1)) (n + 1) (n + 2)

end Bounds

variable {q : Bounds G} [MeasurableConstSMul G X]

/-- The induction within a round. Earlier sets keep just the rows that are
    still errors after the latest enlargement. -/
theorem Enlargement.round (e : Enlargement q X) (D : Finset G) (r : Approximation X D)
    (A : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i)) (T : Finset G) (ht : 1 ∈ T)
    (h : ℕ) (hh : 0 < h) (k : ℕ) :
    ∃ s : Approximation X (q.after D T h k), (∀ x y, r.rel x y → s.rel x y) ∧
      ∀ i, i < k → ∃ m, BorelTransfer (q.used D T h k) (A i ∩ errors s.rel T) (A i) h m := by
  induction k with
  | zero => exact ⟨r, fun _ _ hx => hx, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨s, hrs, hs⟩ := ih
    obtain ⟨u, hsu, m, hm⟩ := e _ s (A k) (ha k) T ht h hh
    refine ⟨u, fun x y hx => hsu x y (hrs x y hx), ?_⟩
    intro i hi
    rw [Bounds.used]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hik
    · exact ⟨m, hm.widen Finset.subset_union_right⟩
    obtain ⟨m', hm'⟩ := hs i hik
    have sub : A i ∩ errors u.rel T ⊆ A i ∩ errors s.rel T :=
      Set.inter_subset_inter_right _ (errors_mono hsu (Finset.Subset.refl _))
    have hd := (ha i).inter (u.borel.errors_measurable T)
    exact ⟨_, (hm'.restrict sub hd hh le_rfl).widen Finset.subset_union_left⟩

variable [MeasurableEq X]

/-- Stage zero is equality. -/
noncomputable def initial (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    [MeasurableEq X] : Approximation X ({1} : Finset G) where
  rel := Eq
  eqv := eq_equivalence
  borel := measurableSet_eq_fun measurable_fst measurable_snd
  moves := fun x y h => ⟨1, Finset.mem_singleton_self _, (one_smul G x).trans h⟩
  one := Finset.mem_singleton_self _
  symm := by simp

/-- Section 3, iteration of the rounds. The displacement and move sequences
    are exactly those computed from q and T before the listed sets are used. -/
theorem Enlargement.stages (e : Enlargement q X) (T : ℕ → Finset G) (ht : ∀ n, 1 ∈ T n)
    (inc : Monotone T) (exh : ∀ g, ∃ n, g ∈ T n)
    (A : ℕ → Set X) (h0 : A 0 = Set.univ) (ha : ∀ i, MeasurableSet (A i)) :
    ∃ s : Stages G A, s.T = T ∧ s.D = q.D T ∧ s.L = q.L T := by
  let step (n : ℕ) (r : Approximation X (q.D T n)) :=
    e.round _ r A ha (T (n + 1)) (ht _) (n + 1) (Nat.succ_pos _) (n + 2)
  let seq : ∀ n, Approximation X (q.D T n) :=
    Nat.rec (motive := fun n => Approximation X (q.D T n)) (initial G X)
      (fun n r => (step n r).choose)
  have hstep (n : ℕ) : (∀ x y, (seq n).rel x y → (seq (n + 1)).rel x y) ∧
      ∀ i, i < n + 2 → ∃ m, BorelTransfer (q.L T (n + 1))
        (A i ∩ errors (seq (n + 1)).rel (T (n + 1))) (A i) (n + 1) m :=
    (step n (seq n)).choose_spec
  refine ⟨⟨fun n => (seq n).rel, T, q.L T, q.D T, h0, ha, fun n => (seq n).eqv,
    fun n => (seq n).borel, ?_, fun n => (seq n).moves, inc, exh, ht,
    fun n => (seq n).one, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro n k hnk x y hxy
    induction hnk with
    | refl => exact hxy
    | step h ih => exact (hstep _).1 x y ih
  · rintro (_ | n) hn
    · exact (Nat.lt_irrefl _ hn).elim
    exact q.one_used _ _ _ _
  · rintro (_ | n) hn i hi
    · exact (Nat.lt_irrefl _ hn).elim
    exact (hstep n).2 i (Nat.lt_succ_of_le hi)

end SparseErrors
