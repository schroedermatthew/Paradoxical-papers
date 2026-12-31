import SubexponentialRanks.Marks
import SubexponentialRanks.FirstMove

/-! # §5.3. Combining a countable ordered partition of local solutions -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

variable {X O : Type} [LinearOrder O] {R : X → X → Prop}

def earlier (a : ℕ → O) (n i : ℕ) :=
  (Finset.range (n+1)).filter (fun j => a j < a i)

/-- An index in the finite collection counts itself at every later position. -/
theorem position {a : ℕ → O} {n i j : ℕ} (hi : i ≤ n) (l : a i < a j) :
    (earlier a n i).card < (earlier a n j).card := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    obtain ⟨inN,e⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨inN,e.trans l⟩
  · intro inc
    have h : i ∈ earlier a n j :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),l⟩
    exact lt_irrefl (a i) (Finset.mem_filter.mp (inc h)).2

def internal (R : X → X → Prop) (label : X → ℕ) (i : ℕ) (x y : X) :=
  R x y ∧ label x = i ∧ label y = i

variable [MeasurableSpace X]

/-- Exhaust the pieces by finite collections. At time n translate every
active range into its own interval, using the number of earlier pieces. -/
theorem glue (label : X → ℕ) (m : Measurable label) (a : ℕ → O)
    (order : ∀ x y, R x y → label x = label y ∨ a (label x) < a (label y))
    (localRanks : ∀ i, ∃ u, Ranks (internal R label i) u) : ∃ u, Ranks R u := by
  choose v hv using localRanks
  have bound (n) : ∃ M : ℤ, 0 ≤ M ∧ ∀ i ≤ n, ∀ x, |v i n x| ≤ M := by
    have b : (⋃ i ∈ Iic n, abs '' range (v i n)).Finite :=
      (finite_Iic n).biUnion fun i _ => ((hv i).2.1 n).image _
    obtain ⟨k,hk⟩ := b.bddAbove
    exact ⟨max 0 k,le_max_left _ _,fun i hi x =>
      le_trans (hk (mem_iUnion₂.mpr ⟨i,hi,mem_image_of_mem _ (mem_range_self x)⟩))
        (le_max_right _ _)⟩
  choose M pos hM using bound
  let off (n i : ℕ) : ℤ := (earlier a n i).card * (2*M n + 1)
  let w (n i) (x : X) := v i n x + off n i
  let u (n : ℕ) (x : X) := if label x ≤ n then w n (label x) x else 0
  refine ⟨u,?_,?_,?_⟩
  · intro n
    have meas : Measurable (fun p : X × ℕ => w n p.2 p.1) :=
      measurable_from_prod_countable_left fun i => ((hv i).1 n).add (measurable_const (a := off n i))
    exact Measurable.ite (measurableSet_le m measurable_const)
      (meas.comp (measurable_id.prodMk m)) measurable_const
  · intro n
    have b : (⋃ i ∈ Iic n, range (w n i)).Finite := by
      refine (finite_Iic n).biUnion fun i _ => ?_
      exact (((hv i).2.1 n).image (fun z => z + off n i)).subset
        (range_subset_iff.mpr fun x => mem_image_of_mem _ (mem_range_self x))
    refine (b.insert 0).subset (range_subset_iff.mpr fun x => ?_)
    unfold u
    split
    · exact .inr (mem_iUnion₂.mpr ⟨label x,‹_›,mem_range_self x⟩)
    · exact .inl rfl
  · intro x y e
    rcases order x y e with eq|lt
    · filter_upwards [eventually_ge_atTop (label x),
        (hv (label x)).2.2 x y ⟨e,rfl,eq.symm⟩] with n h t
      simp only [u,← eq,ite_eq_left h,w]
      exact add_lt_add_left t _
    · filter_upwards [eventually_ge_atTop (label x),eventually_ge_atTop (label y)] with n p q
      have t : ((earlier a n (label x)).card : ℤ)+1 ≤ (earlier a n (label y)).card := by
        have a := position p lt
        omega
      have d := mul_le_mul_of_nonneg_right t (show 0 ≤ 2*M n + 1 by linarith [pos n])
      have xh := (abs_le.mp (hM n _ p x)).2
      have yh := (abs_le.mp (hM n _ q y)).1
      simp only [u,ite_eq_left p,ite_eq_left q,w,off]
      linarith

theorem reverse_rank {R : X → X → Prop} {u : ℕ → X → ℤ} (h : Ranks (flip R) u) :
    Ranks R (fun i x => -(u i x)) := by
  refine ⟨fun n => (h.1 n).neg,?_,?_⟩
  · exact fun n => ((h.2.1 n).image Neg.neg).subset
      (range_subset_iff.mpr fun x => mem_image_of_mem _ (mem_range_self x))
  · exact fun x y e => (h.2.2 y x e).mono fun _ l => neg_lt_neg l

/-- Inputs for the unresolved construction of the single-task ordered pieces.
A backward piece uses the reversed relation. -/
def MarkedPieces (R : X → X → Prop) :=
  ∃ (label : X → ℕ) (a : ℕ → ℚ), Measurable label ∧
    (∀ x y, R x y → label x = label y ∨ a (label x) < a (label y)) ∧
    ∀ i, Nonempty (Marking.Data (internal R label i)) ∨
      Nonempty (Marking.Data (flip (internal R label i)))

theorem restrict_finite (G : LocallyFinite R) {label : X → ℕ} (m : Measurable label) (i : ℕ) :
    LocallyFinite (internal R label i) :=
  ⟨G.test.and (((m.comp measurable_fst).eq measurable_const).and
    ((m.comp measurable_snd).eq measurable_const)),
    fun x => (G.finite x).subset (fun _ e => e.1)⟩

theorem ranks_of_pieces [StandardBorelSpace X] (G : LocallyFinite R)
    (H : LocallyFinite (flip R)) (pieces : MarkedPieces R) : ∃ u, Ranks R u := by
  obtain ⟨label,a,m,order,marks⟩ := pieces
  apply glue label m a order
  intro i
  rcases marks i with d|d
  · exact (proposition3_of_marks (restrict_finite G m i) d.some).2
  · have back : LocallyFinite (flip (internal R label i)) := by
      have eq : flip (internal R label i) = internal (flip R) label i := by
        funext x y
        exact propext ⟨fun e => ⟨e.1,e.2.symm⟩,fun e => ⟨e.1,e.2.symm⟩⟩
      rw [eq]
      exact restrict_finite H m i
    obtain ⟨u,hu⟩ := (proposition3_of_marks back d.some).2
    exact ⟨_,reverse_rank hu⟩

end SubexponentialRanks
