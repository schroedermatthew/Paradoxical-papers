import Paper1.Examples91
import Paper1.Proposition94
import Mathlib.Logic.Equiv.Bool

/-!
# A forest without an invariant probability for Proposition 9.4

Each vertex has two children on the other side. Each child has a unique parent, and the
3-adic coordinate distinguishes the successive ancestors. The two labels from either side
partition the other side by their ranges, making an invariant probability impossible.
-/

namespace Paper1

open Topology TopologicalSpace MeasureTheory

/-- A 3-adic coordinate, a sequence of bits and the side of the vertex. -/
abbrev BranchSpace := ℤ_[3] × (ℕ → Bool) × Bool

instance : IsCantor BranchSpace where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton := by
    rintro ⟨z, p⟩ h
    refine IsCantor.not_isOpen_singleton z ?_
    have h1 := h.preimage (show Continuous (fun t : ℤ_[3] => (t, p)) from
      continuous_id.prodMk continuous_const)
    have e : (fun t : ℤ_[3] => (t, p)) ⁻¹' {(z, p)} = {z} := by
      ext t
      simp
    rwa [e] at h1

noncomputable scoped instance : MeasurableSpace BranchSpace := borel _
scoped instance : BorelSpace BranchSpace := ⟨rfl⟩

private def sheet (s : Bool) : Set BranchSpace := {x | x.2.2 = s}

private theorem clopen_sheet (s : Bool) : IsClopen (sheet s) :=
  (isClopen_discrete {s}).preimage (continuous_snd.comp continuous_snd)

/-- A label specifies its starting side and the first bit at the endpoint. -/
def branchSides : SideData (Bool × Bool) BranchSpace where
  A := sheet false
  B := sheet true
  D i := sheet i.1
  R i := sheet (!i.1) ∩ {x | x.2.1 0 = i.2}
  isClopen_A := clopen_sheet false
  isClopen_B := clopen_sheet true
  disjoint := Set.disjoint_left.2 fun _ h₀ h₁ => Bool.false_ne_true (Eq.trans (Eq.symm h₀) h₁)
  isClopen_D i := clopen_sheet i.1
  isClopen_R i := (clopen_sheet (!i.1)).inter
    ((isClopen_discrete {i.2}).preimage ((continuous_apply 0).comp
      (continuous_fst.comp continuous_snd)))
  opposite := by
    rintro ⟨s, b⟩
    cases s
    · exact Or.inl ⟨subset_rfl, Set.inter_subset_left⟩
    · exact Or.inr ⟨subset_rfl, Set.inter_subset_left⟩

private def prepend (b : Bool) (w : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => w n

private theorem continuous_prepend (b : Bool) : Continuous (prepend b) := by
  refine continuous_pi fun n => ?_
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

private noncomputable def parent (x : BranchSpace) : BranchSpace :=
  (x.1 - 1, (fun n => x.2.1 (n + 1)), !x.2.2)

private theorem continuous_parent : Continuous parent :=
  (continuous_fst.sub continuous_const).prodMk ((continuous_pi fun n =>
    (continuous_apply (n + 1)).comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_of_discreteTopology (f := Bool.not)).comp (continuous_snd.comp continuous_snd)))

/-- The maps go to the other side, prepend a bit, and increase the 3-adic coordinate by one. -/
noncomputable def branchTuple : branchSides.Tuples := fun i =>
  { toFun := fun p => ⟨(p.1.1 + 1, prepend i.2 p.1.2.1, !i.1), rfl, rfl⟩
    invFun := fun p => ⟨parent p.1, by
      change (!p.1.2.2) = i.1
      rw [show p.1.2.2 = !i.1 from p.2.1, Bool.not_not]⟩
    left_inv := fun p => Subtype.ext (Prod.ext (add_sub_cancel_right _ _)
      (Prod.ext rfl ((Bool.not_not i.1).trans (Eq.symm p.2))))
    right_inv := by
      intro p
      refine Subtype.ext (Prod.ext (sub_add_cancel _ _) (Prod.ext ?_ (Eq.symm p.2.1)))
      funext n
      cases n
      · exact Eq.symm p.2.2
      · rfl
    continuous_toFun := (((continuous_fst.comp continuous_subtypeVal).add continuous_const).prodMk
      (((continuous_prepend i.2).comp ((continuous_fst.comp continuous_snd).comp
        continuous_subtypeVal)).prodMk continuous_const)).subtype_mk _
    continuous_invFun := (continuous_parent.comp continuous_subtypeVal).subtype_mk _ }

/-! ### A walk without immediate reversals cannot return -/

private theorem incoming_unique {i j : Bool × Bool} {x : BranchSpace}
    (hi : x ∈ branchSides.R i) (hj : x ∈ branchSides.R j) : i = j :=
  Prod.ext (Bool.not_injective (Eq.trans (Eq.symm hi.1) hj.1)) (Eq.trans (Eq.symm hi.2) hj.2)

private theorem swap_to_parent {i : Bool × Bool} {x : BranchSpace} (hx : x ∈ branchSides.R i) :
    swap (branchTuple i) x = parent x :=
  swap_right (branchSides.disjoint_DR i) (branchTuple i) hx

private theorem parent_iterate_injective (x : BranchSpace) :
    Function.Injective (fun n : ℕ => parent^[n] x) := by
  have h : ∀ n : ℕ, (parent^[n] x).1 = x.1 - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (parent^[n] x).1 - 1 = _
      rw [ih, Nat.cast_succ, sub_add_eq_sub_sub]
  intro n m he
  have he' := congrArg Prod.fst he
  change (parent^[n] x).1 = (parent^[m] x).1 at he'
  rw [h, h] at he'
  exact Nat.cast_injective (sub_right_inj.mp he')

/-- Once a reduced walk takes an edge to a child, the only edge back to a parent is the one
just used. Hence every following step also goes to a child. -/
private theorem follows_children {w : List (Bool × Bool)} {x y : BranchSpace}
    (hc : w.IsChain (· ≠ ·)) (hf : branchSides.Follows branchTuple w x y)
    (hD : ∀ i ∈ w.head?, x ∈ branchSides.D i) :
    parent^[w.length] y = x ∧ ∀ i ∈ w.head?, parent^[w.length - 1] y ∈ branchSides.R i := by
  induction w generalizing x with
  | nil => exact ⟨Eq.symm hf, by simp⟩
  | cons i w ih =>
    obtain ⟨h₁, h₂⟩ := List.isChain_cons.1 hc
    obtain ⟨_, ht⟩ := hf
    have hR := swap_mem_right (branchTuple i) (hD i (by simp))
    have hnext : ∀ j ∈ w.head?, swap (branchTuple i) x ∈ branchSides.D j := by
      intro j hj
      cases w with
      | nil => simp at hj
      | cons k u =>
        obtain rfl : k = j := by simpa using hj
        rcases ht.1 with h | h
        · exact h
        · exact False.elim (h₁ _ hj (incoming_unique hR h))
    obtain ⟨he, _⟩ := ih h₂ ht hnext
    constructor
    · rw [List.length_cons, Function.iterate_succ_apply', he, ← swap_to_parent hR,
        swap_swap (branchSides.disjoint_DR i)]
    · simpa [he] using hR

/-- A reduced walk from an ancestor of `y` to `y` follows the child edges. If it first
goes to its parent, the shorter walk must immediately return by that same label. -/
private theorem follows_from_ancestor {w : List (Bool × Bool)} {x y : BranchSpace} {n : ℕ}
    (hc : w.IsChain (· ≠ ·)) (hf : branchSides.Follows branchTuple w x y)
    (ha : parent^[n] y = x) :
    w.length = n ∧ ∀ i ∈ w.head?, parent^[n - 1] y ∈ branchSides.R i := by
  induction w generalizing x n with
  | nil =>
    exact ⟨parent_iterate_injective y ((Eq.symm hf).trans ha.symm), by simp⟩
  | cons i w ih =>
    rcases hf.1 with hD | hR
    · obtain ⟨he, h⟩ := follows_children hc hf (by simpa using hD)
      have hn : (i :: w).length = n := parent_iterate_injective y (he.trans ha.symm)
      exact ⟨hn, hn ▸ h⟩
    · obtain ⟨h₁, h₂⟩ := List.isChain_cons.1 hc
      have he : parent^[n + 1] y = swap (branchTuple i) x := by
        rw [Function.iterate_succ_apply', ha, swap_to_parent hR]
      obtain ⟨hlen, h⟩ := ih h₂ hf.2 he
      obtain ⟨j, u, rfl⟩ := List.exists_cons_of_ne_nil
        (show w ≠ [] from fun hw => by simp [hw] at hlen)
      have hj := h j (by simp)
      rw [Nat.add_sub_cancel, ha] at hj
      exact False.elim (h₁ j (by simp) (incoming_unique hR hj))

private theorem branch_forest : branchSides.IsForest branchTuple := by
  refine SideData.isForest_iff.2 fun w hw hc x hf => ?_
  have h := follows_from_ancestor (n := 0) hc hf rfl
  exact hw (List.length_eq_zero_iff.mp h.1)

/-! ### No invariant probability -/

private theorem branch_noInvariant : ¬branchSides.HasInvariantProb branchTuple := by
  rintro ⟨μ, hμ, hinv⟩
  have hR (i : Bool × Bool) : μ.real (branchSides.R i) = μ.real (sheet i.1) := by
    have hi := hinv i _ subset_rfl (branchSides.isClopen_D i).2.measurableSet
    have himage : branchSides.label branchTuple i '' branchSides.D i = branchSides.R i :=
      (branchSides.label branchTuple i).image_source_eq_target
    rw [himage] at hi
    exact congrArg ENNReal.toReal hi
  have h (s : Bool) : μ.real (sheet (!s)) = μ.real (sheet s) + μ.real (sheet s) := by
    have hd : Disjoint (branchSides.R (s, false)) (branchSides.R (s, true)) :=
      Set.disjoint_left.2 fun _ h₀ h₁ => Bool.false_ne_true (Eq.trans (Eq.symm h₀.2) h₁.2)
    have hu : sheet (!s) = branchSides.R (s, false) ∪ branchSides.R (s, true) := by
      ext x
      change x ∈ sheet (!s) ↔ (x ∈ sheet (!s) ∧ x.2.1 0 = false) ∨
        (x ∈ sheet (!s) ∧ x.2.1 0 = true)
      cases x.2.1 0 <;> simp
    rw [hu, measureReal_union hd (branchSides.isClopen_R _).2.measurableSet, hR, hR]
  have hu : sheet false ∪ sheet true = Set.univ := by
    ext x
    cases hx : x.2.2 <;> simp [sheet, hx]
  have ht : μ.real (sheet false) + μ.real (sheet true) = 1 := by
    have hd : Disjoint (sheet false) (sheet true) := branchSides.disjoint
    rw [← measureReal_union hd (clopen_sheet true).2.measurableSet, hu, probReal_univ]
  have h₀ := h false
  have h₁ := h true
  simp only [Bool.not_false, Bool.not_true] at h₀ h₁
  linarith

/-- **The second subspace in Proposition 9.4 can be nonempty**, even when at least
two labels are required at every vertex as in the final remark of Section 9.4. -/
theorem example94_noInvariant :
    branchSides.IsForest branchTuple ∧ ¬branchSides.HasInvariantProb branchTuple ∧
    ∀ x ∈ branchSides.A ∪ branchSides.B, 2 ≤ {i | branchSides.Present i x}.ncard := by
  refine ⟨branch_forest, branch_noInvariant, fun x _ => ?_⟩
  have hd : (x.2.2, false) ≠ (x.2.2, true) := by simp
  rw [← Set.ncard_pair hd]
  refine Set.ncard_le_ncard ?_
  intro i hi
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl <;> exact Or.inl rfl

end Paper1
