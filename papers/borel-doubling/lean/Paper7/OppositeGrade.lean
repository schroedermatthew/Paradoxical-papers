import Paper7.OppositeFlow

/-! # Paper 7, §§15.1–15.2. The score of a specified routing

The product of a word acts from the right. An occurrence with suffix
`b` therefore has position `b.length + 1` on its path. The suffix and
the current point determine the only possible starting point. This
makes the position test a countable union of Borel tests.
-/

noncomputable section
open Function Set Classical Paper7.Threshold

namespace Paper7.TreeGame.Fine.Choice
variable {n r : ℕ} {f : X n → X n} (s : Choice n r f)

def Late (i : Palette n) (x : X n) (k : ℕ) :=
  ∃ (z : X n) (a b : List (Palette n)), (s.w z).val = a ++ i :: b ∧
    run b z = x ∧ k ≤ b.length + 1

theorem late_monotone {i : Palette n} {x : X n} {k m : ℕ}
    (h : s.Late i x k) (hm : m ≤ k) : s.Late i x m := by
  obtain ⟨z,a,b,e,hz,hk⟩ := h
  exact ⟨z,a,b,e,hz,hm.trans hk⟩

theorem late_bound {i : Palette n} {x : X n} {k : ℕ} (h : s.Late i x k) : k ≤ r := by
  obtain ⟨z,a,b,e,_,hk⟩ := h
  have le := (s.w z).property
  rw [e,List.length_append,List.length_cons] at le
  omega

theorem late_one (i : Palette n) (x : X n) : s.Late i x 1 ↔ s.Uses i x := by
  constructor
  · rintro ⟨z,a,b,e,h,_⟩
    exact ⟨z,a,b,e,h⟩
  · rintro ⟨z,a,b,e,h⟩
    exact ⟨z,a,b,e,h,Nat.succ_pos _⟩

theorem measurable_late (i : Palette n) (k : ℕ) : MeasurableSet {x | s.Late i x k} := by
  let T := fun (_a b : List (Palette n)) (t : Word n r) =>
    {x : X n | s.w (((b.map generator).prod)⁻¹ • x) = t}
  let P := fun (a b : List (Palette n)) (t : Word n r) =>
    t.val = a ++ i :: b ∧ k ≤ b.length + 1
  have eq : {x | s.Late i x k} = ⋃ a, ⋃ b, ⋃ t, ⋃ (_ : P a b t), T a b t := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨z,a,b,e,rfl,hk⟩
      exact ⟨a,b,s.w z,⟨e,hk⟩,by simp [T,run]⟩
    · rintro ⟨a,b,t,⟨e,hk⟩,h⟩
      change s.w (((b.map generator).prod)⁻¹ • x) = t at h
      exact ⟨_,a,b,by rw [h,e],by rw [run,smul_inv_smul],hk⟩
  rw [eq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
      (s.borel t).preimage (continuous_const_smul ((b.map generator).prod)⁻¹).measurable

/-- Highest position among traversals departing from x in color i. -/
def grade (i : Palette n) (x : X n) :=
  ((Finset.range (r+1)).filter (s.Late i x)).sup id

theorem grade_le (i : Palette n) (x : X n) : s.grade i x ≤ r := by
  apply Finset.sup_le
  intro k hk
  exact s.late_bound (Finset.mem_filter.mp hk).2

theorem grade_ge (i : Palette n) (x : X n) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ s.grade i x ↔ s.Late i x k := by
  constructor
  · intro h
    by_contra no
    have le : s.grade i x ≤ k-1 := by
      apply Finset.sup_le
      intro a ha
      have lt : a < k := lt_of_not_ge fun e =>
        no (s.late_monotone (Finset.mem_filter.mp ha).2 e)
      change a ≤ k-1
      omega
    omega
  · intro h
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (s.late_bound h)),h⟩)

theorem measurable_grade (i : Palette n) : Measurable (s.grade i) := by
  have m (k : ℕ) : MeasurableSet {x | k ≤ s.grade i x} := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [s.grade_ge i _ (Nat.succ_pos k)]
      exact s.measurable_late i _
  apply measurable_to_countable'
  intro k
  have eq : {x | s.grade i x = k} =
      {x | k ≤ s.grade i x} \ {x | k+1 ≤ s.grade i x} := by
    ext x
    simp only [mem_ofPred_eq,mem_sdiff]
    omega
  change MeasurableSet {x | s.grade i x = k}
  rw [eq]
  exact (m k).diff (m (k+1))

def Marked (x : X n) :=
  ∃ i, (star x).has i ∧ s.Uses i x ∧ s.Uses i (turn i x)

theorem measurable_marked : MeasurableSet {x | s.Marked x} := by
  have m (i) : MeasurableSet {x | s.Uses i x} := by
    simp only [← s.late_one]
    exact s.measurable_late _ _
  simp only [Marked,Set.ofPred_exists,← active]
  exact MeasurableSet.iUnion fun i =>
    (isOpen_ne_fun (continuous_turn i) continuous_id).measurableSet.inter ((m i).inter ((m i).preimage (continuous_turn i).measurable))

/-- Score read at the head of the edge, zero unless the net flow is positive. -/
def crossingScore (i : Palette n) (x : X n) :=
  if 0 < s.routes.net s.routes.R i x then s.grade i (turn i x) else 0

theorem measurable_crossingScore (i : Palette n) : Measurable (s.crossingScore i) :=
  ((s.measurable_grade i).comp (continuous_turn i).measurable).ite
    (measurableSet_lt measurable_const (s.routes.measurable_net _ _)) measurable_const

theorem crossingScore_le (i : Palette n) (x : X n) : s.crossingScore i x ≤ r := by
  unfold crossingScore
  split
  · exact s.grade_le _ _
  · exact Nat.zero_le _

theorem crossingScore_pos (i : Palette n) (x : X n) :
    0 < s.crossingScore i x ↔ 0 < s.routes.net s.routes.R i x := by
  unfold crossingScore
  split
  · rename_i h
    refine iff_of_true ?_ h
    apply (s.grade_ge _ _ (k := 1) le_rfl).mpr
    rw [s.late_one]
    by_cases e : s.Uses i x ∧ s.Uses i (turn i x)
    · exact e.2
    exact (s.net_pos i x e).mp h
  · simp_all

end Paper7.TreeGame.Fine.Choice
