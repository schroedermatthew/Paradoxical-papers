import Paper10.Transport
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.List
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Paper 10: choices on the members of a Borel family (Sections 2 and 8)

Where a choice between finitely many possibilities is needed on every member of a Borel family, the paper uses a Borel order of the
space. Here a choice on a finite set `K` is described by a function from `K` to the natural numbers. There are countably many Borel
functions on `X` such that every such function agrees on `K` with one of them. On each member we take the first function in the list
that has the required property.
-/

namespace Paper10

open MeasureTheory Set Function

variable {X : Type*} {φ : X → ℝ}

/-- The function that a list of rational intervals with values describes: the sum of the values of all intervals that contain `φ x`. -/
noncomputable def pattern (φ : X → ℝ) (w : List (ℚ × ℚ × ℕ)) (x : X) : ℕ :=
  (w.map fun t => open Classical in if (t.1 : ℝ) < φ x ∧ φ x < t.2.1 then t.2.2 else 0).sum

theorem measurable_pattern [MeasurableSpace X] (hφm : Measurable φ) (w : List (ℚ × ℚ × ℕ)) : Measurable (pattern φ w) := by
  classical
  induction w with
  | nil => exact measurable_const
  | cons t w ih =>
    have h : pattern φ (t :: w) = fun x => (if (t.1 : ℝ) < φ x ∧ φ x < t.2.1 then t.2.2 else 0) + pattern φ w x := by
      funext x
      simp only [pattern, List.map_cons, List.sum_cons]
    rw [h]
    have h1 : MeasurableSet {x | (t.1 : ℝ) < φ x} := measurableSet_lt measurable_const hφm
    have h2 : MeasurableSet {x | φ x < (t.2.1 : ℝ)} := measurableSet_lt hφm measurable_const
    exact Measurable.add (Measurable.ite (h1.inter h2) measurable_const measurable_const) ih

/-- Every function on a finite set is described by a list. -/
theorem exists_pattern (hφ : Injective φ) {F : Set X} (hF : F.Finite) (g : X → ℕ) : ∃ w, ∀ x ∈ F, pattern φ w x = g x := by
  classical
  -- a rational interval around each point of `F` that contains no other point of `F`
  have h1 : ∀ x, ∃ t : ℚ × ℚ, (t.1 : ℝ) < φ x ∧ φ x < t.2 ∧ ∀ y ∈ F, y ≠ x → ¬((t.1 : ℝ) < φ y ∧ φ y < t.2) := by
    intro x
    obtain ⟨ε, hε, h2⟩ : ∃ ε > 0, ∀ y ∈ F, y ≠ x → ε ≤ |φ y - φ x| := by
      induction F, hF using Set.Finite.induction_on with
      | empty => exact ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
      | @insert z F _ _ ih =>
        obtain ⟨ε, hε, h2⟩ := ih
        by_cases hz : z = x
        · refine ⟨ε, hε, fun y hy hne => ?_⟩
          rcases hy with rfl | hy
          · exact absurd hz hne
          · exact h2 y hy hne
        · refine ⟨min ε |φ z - φ x|, lt_min hε (abs_pos.2 (sub_ne_zero.2 (hφ.ne hz))), fun y hy hne => ?_⟩
          rcases hy with rfl | hy
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (h2 y hy hne)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show φ x - ε < φ x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show φ x < φ x + ε by linarith)
    refine ⟨(a, b), ha2, hb1, fun y hy hne h3 => ?_⟩
    have h4 := h2 y hy hne
    rcases le_abs.1 h4 with h5 | h5
    · linarith [h3.2]
    · linarith [h3.1]
  choose t ht1 ht2 ht3 using h1
  refine ⟨hF.toFinset.toList.map fun y => ((t y).1, (t y).2, g y), fun x hx => ?_⟩
  rw [pattern, List.map_map]
  have hnd : hF.toFinset.toList.Nodup := Finset.nodup_toList _
  have hmem : ∀ y ∈ hF.toFinset.toList, y ∈ F := fun y hy => hF.mem_toFinset.1 (Finset.mem_toList.1 hy)
  have hxl : x ∈ hF.toFinset.toList := Finset.mem_toList.2 (hF.mem_toFinset.2 hx)
  rw [Finset.sum_map_toList]
  rw [Finset.sum_eq_single x]
  · exact ite_eq_left ⟨ht1 x, ht2 x⟩
  · intro y hy hne
    exact ite_eq_right (ht3 y x hx (Ne.symm hne))
  · intro h; exact absurd (hF.mem_toFinset.2 hx) h

/-- Countably many Borel functions with values in the natural numbers that agree with every function on every finite set. -/
theorem exists_patterns [MeasurableSpace X] (hφ : Injective φ) (hφm : Measurable φ) :
    ∃ c : ℕ → X → ℕ, (∀ n, Measurable (c n)) ∧ ∀ F : Set X, F.Finite → ∀ g : X → ℕ, ∃ n, ∀ x ∈ F, c n x = g x := by
  refine ⟨fun n => pattern φ ((Encodable.decode n).getD []), fun n => measurable_pattern hφm _, fun F hF g => ?_⟩
  obtain ⟨w, hw⟩ := exists_pattern hφ hF g
  refine ⟨Encodable.encode w, fun x hx => ?_⟩
  change pattern φ ((Encodable.decode (Encodable.encode w)).getD []) x = g x
  rw [Encodable.encodek]; exact hw x hx

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {𝒦 : Set (Set X)}

/-- **Choices on a Borel family.** Let `Q K c` be a condition on the restriction of the function `c` to the member `K`. If it is
satisfied by some function for every member, and if it is a Borel condition for every Borel function, then one Borel function satisfies
it for all members. -/
theorem MPRel.IsFam.exists_choice (h : R.IsFam 𝒦) (hφ : Injective φ) (hφm : Measurable φ) {Q : Set X → (X → ℕ) → Prop}
    (hloc : ∀ K ∈ 𝒦, ∀ c c' : X → ℕ, (∀ x ∈ K, c x = c' x) → Q K c → Q K c')
    (hm : ∀ c, Measurable c → MeasurableSet {x | ∃ K ∈ 𝒦, x ∈ K ∧ Q K c}) (hex : ∀ K ∈ 𝒦, ∃ c, Q K c) :
    ∃ c, Measurable c ∧ ∀ K ∈ 𝒦, Q K c := by
  classical
  obtain ⟨c, hc, hint⟩ := exists_patterns hφ hφm
  -- the first function that satisfies the condition on the member that contains `x`
  let p : X → ℕ → Prop := fun x n => x ∉ ⋃₀ 𝒦 ∨ ∃ K ∈ 𝒦, x ∈ K ∧ Q K (c n)
  have hp : ∀ x, ∃ n, p x n := by
    intro x
    by_cases hx : x ∈ ⋃₀ 𝒦
    · obtain ⟨K, hK, hxK⟩ := hx
      obtain ⟨g, hg⟩ := hex K hK
      obtain ⟨n, hn⟩ := hint K (h.finite K hK) g
      exact ⟨n, .inr ⟨K, hK, hxK, hloc K hK g (c n) (fun y hy => (hn y hy).symm) hg⟩⟩
    · exact ⟨0, .inl hx⟩
  let N : X → ℕ := fun x => Nat.find (hp x)
  have hN : Measurable N := measurable_find hp fun n => h.measurableSet_sUnion.compl.union (hm (c n) (hc n))
  refine ⟨fun x => c (N x) x, ?_, fun K hK => ?_⟩
  · refine measurable_to_countable' fun a => ?_
    have h1 : (fun x => c (N x) x) ⁻¹' {a} = ⋃ n, (N ⁻¹' {n} ∩ c n ⁻¹' {a}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨N x, rfl, h⟩, fun ⟨n, h1, h2⟩ => by rw [h1]; exact h2⟩
    rw [h1]
    exact MeasurableSet.iUnion fun n => (hN (measurableSet_singleton n)).inter (hc n (measurableSet_singleton a))
  · -- the first index is constant on each member
    obtain ⟨y, hy⟩ := h.nonempty K hK
    have h1 : ∀ x ∈ K, ∀ n, p x n ↔ Q K (c n) := by
      intro x hx n
      constructor
      · rintro (h2 | ⟨L, hL, h2, h3⟩)
        · exact absurd ⟨K, hK, hx⟩ h2
        · rwa [h.eq_of_mem hK hL hx h2]
      · exact fun h2 => .inr ⟨K, hK, hx, h2⟩
    have h2 : ∀ x ∈ K, N x = N y := by
      intro x hx
      have h3 : p x = p y := funext fun n => propext ((h1 x hx n).trans (h1 y hy n).symm)
      simp only [N, h3]
    have h3 : Q K (c (N y)) := (h1 y hy _).1 (Nat.find_spec (hp y))
    exact hloc K hK _ _ (fun x hx => by rw [h2 x hx]) h3

end Paper10
