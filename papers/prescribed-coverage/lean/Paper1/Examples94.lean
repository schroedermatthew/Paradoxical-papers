import Paper1.Examples91
import Paper1.Proposition94

/-!
# An example for Proposition 9.4

The space is two copies of the 3-adic integers, one for each side. The label `false` sends `(z, 0)` to
`(z, 1)`, and the label `true` sends it to `(z + 1, 1)`. The graph consists of infinite lines, and two
labels are present at every vertex. So the first of the two subspaces in Proposition 9.4 is not always empty, and
`proposition94_regular` applies to it. The normalized Haar measures of the two copies give an invariant
probability here. So this example does not belong to the second subspace.
-/

namespace Paper1

open Topology TopologicalSpace

/-- Two copies of the 3-adic integers. -/
abbrev TwoSheets := ℤ_[3] × Bool

instance : IsCantor TwoSheets where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton := by
    rintro ⟨z, b⟩ h
    refine IsCantor.not_isOpen_singleton z ?_
    have h1 : IsOpen ((fun z' : ℤ_[3] => (z', b)) ⁻¹' {(z, b)}) :=
      h.preimage (continuous_id.prodMk continuous_const)
    have e : (fun z' : ℤ_[3] => (z', b)) ⁻¹' {(z, b)} = {z} := by
      ext z'
      simp
    rwa [e] at h1

theorem isClopen_sheet (b : Bool) : IsClopen {p : TwoSheets | p.2 = b} :=
  (isClopen_discrete {b}).preimage continuous_snd

/-- The sides are the two copies. Both labels are defined on the whole first copy. -/
def twoSides : SideData Bool TwoSheets where
  A := {p | p.2 = false}
  B := {p | p.2 = true}
  D _ := {p | p.2 = false}
  R _ := {p | p.2 = true}
  isClopen_A := isClopen_sheet false
  isClopen_B := isClopen_sheet true
  disjoint := Set.disjoint_left.2 fun p h1 h2 => by
    have h3 : false = true := h1.symm.trans h2
    exact Bool.false_ne_true h3
  isClopen_D _ := isClopen_sheet false
  isClopen_R _ := isClopen_sheet true
  opposite _ := Or.inl ⟨subset_rfl, subset_rfl⟩

/-- The shift of a label. -/
def shiftOf : Bool → ℤ
  | false => 0
  | true => 1

/-- The tuple of the two translations. -/
noncomputable def twoShifts : twoSides.Tuples := fun i =>
  { toFun := fun p => ⟨(p.1.1 + (shiftOf i : ℤ), true), rfl⟩
    invFun := fun p => ⟨(p.1.1 - (shiftOf i : ℤ), false), rfl⟩
    left_inv := fun p => Subtype.ext (Prod.ext (add_sub_cancel_right _ _) p.2.symm)
    right_inv := fun p => Subtype.ext (Prod.ext (sub_add_cancel _ _) p.2.symm)
    continuous_toFun := (((continuous_fst.comp continuous_subtype_val).add
      continuous_const).prodMk continuous_const).subtype_mk _
    continuous_invFun := (((continuous_fst.comp continuous_subtype_val).sub
      continuous_const).prodMk continuous_const).subtype_mk _ }

/-- The number of a vertex on its line. -/
def position (n : ℤ) : Bool → ℤ
  | false => -2 * n
  | true => 1 - 2 * n

/-- One step along a label moves by one on the line. The direction depends on the label and the side. -/
theorem swap_twoShifts (i b : Bool) (z : ℤ_[3]) (n : ℤ) : ∃ n' : ℤ,
    swap (twoShifts i) (z + n, b) = (z + n', !b) ∧
      position n' (!b) = position n b + if i = b then 1 else -1 := by
  cases b
  · refine ⟨n + shiftOf i, ?_, ?_⟩
    · have h1 : ((z + n, false) : TwoSheets) ∈ twoSides.D i := rfl
      rw [swap_left (twoShifts i) h1]
      change ((z + n + (shiftOf i : ℤ), true) : TwoSheets) = _
      rw [Int.cast_add, add_assoc]
      rfl
    · cases i <;> simp [position, shiftOf] <;> ring
  · refine ⟨n - shiftOf i, ?_, ?_⟩
    · have h1 : ((z + n, true) : TwoSheets) ∈ twoSides.R i := rfl
      rw [swap_right (twoSides.disjoint_DR i) (twoShifts i) h1]
      change ((z + n - (shiftOf i : ℤ), false) : TwoSheets) = _
      rw [Int.cast_sub, add_sub_assoc]
      rfl
    · cases i <;> simp [position, shiftOf] <;> ring

/-- The other label moves in the same direction from the other side. -/
theorem same_direction : ∀ i j b : Bool, i ≠ j →
    (if j = !b then (1 : ℤ) else -1) = if i = b then 1 else -1 := by decide

/-- Along a word with distinct consecutive indices the direction never changes. -/
theorem follows_twoShifts : ∀ (w : List Bool) (ε : ℤ), w.IsChain (· ≠ ·) → ∀ (z : ℤ_[3]) (n : ℤ) (b : Bool)
    (x : TwoSheets), twoSides.Follows twoShifts w (z + n, b) x →
      (∀ i ∈ w.head?, (if i = b then 1 else -1) = ε) →
        ∃ (n' : ℤ) (b' : Bool), x = (z + n', b') ∧ position n' b' = position n b + ε * w.length
  | [], ε, _, z, n, b, x, hx, _ => ⟨n, b, hx.symm, by simp⟩
  | i :: w, ε, hw, z, n, b, x, ⟨_, hx⟩, hε => by
    obtain ⟨h1, h2⟩ := List.isChain_cons.1 hw
    have hi : (if i = b then 1 else -1) = ε := hε i (by simp)
    obtain ⟨n₁, h3, h4⟩ := swap_twoShifts i b z n
    rw [h3] at hx
    obtain ⟨n', b', h5, h6⟩ := follows_twoShifts w ε h2 z n₁ (!b) x hx fun j hj =>
      (same_direction i j b (h1 j hj)).trans hi
    refine ⟨n', b', h5, ?_⟩
    rw [h6, h4, hi, List.length_cons]
    push_cast
    ring

/-- **The two translations give a forest without parallel edges**, and two labels are present at every
vertex. So the hypotheses of `proposition94_regular` can be satisfied. -/
theorem example94 : twoSides.IsForest twoShifts ∧
    ∀ x ∈ twoSides.A ∪ twoSides.B, 2 ≤ {i | twoSides.Present i x}.ncard := by
  constructor
  · refine SideData.isForest_iff.2 fun w hw hc x hx => ?_
    obtain ⟨z, b⟩ := x
    obtain ⟨i, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    have h1 : ((z, b) : TwoSheets) = (z + ((0 : ℤ) : ℤ_[3]), b) := by simp
    rw [h1] at hx
    obtain ⟨n', b', h2, h3⟩ := follows_twoShifts (i :: w') _ hc z 0 b _ hx fun j hj => by
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hj
      rw [← hj]
    obtain ⟨h4, rfl⟩ := Prod.ext_iff.1 h2
    have h5 : (0 : ℤ) = n' := Int.cast_injective (add_left_cancel h4)
    subst h5
    have h6 : (if i = b then (1 : ℤ) else -1) * ((i :: w').length : ℤ) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · split_ifs at h7
      omega
    · simp at h7
      omega
  · intro x hx
    have e : {i | twoSides.Present i x} = Set.univ := Set.eq_univ_of_forall fun _ => hx
    rw [e, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]

end Paper1
