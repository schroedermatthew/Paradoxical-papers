import Paper7.PatchExtendSwaps

/-! # Paper 7 §11. Extending a prescribed array patch

Colors of all occurrences meeting W are frozen, as are the given moves
at W, including unused colors. The exterior hypothesis accounts for every
prescribed nontrivial move off W by a frozen incidence. This leaves each
fresh occurrence free to use its assigned color at both endpoints.
-/

noncomputable section

open Set Function Classical Paper7.Arrows
open Paper7.Arrays.Example (Alphabet)

namespace Paper7.Patch

/-- Keep every prescribed occurrence, also on arrows entering W. All the
moves of the extended action still belong to one finite symmetric list. -/
theorem extend_all {n : ℕ} {Y G : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Group G] [MulAction G Y] (u : Rule Y n) (W : Set Y) (mw : MeasurableSet W)
    (c : Y × Fin n → Alphabet n) (mc : Measurable c) (r : Alphabet n → Y → Y)
    (mr : ∀ i, Measurable (r i)) (ir : ∀ i, Involutive (r i)) (id0 : ∀ x, r 0 x = x)
    (linked : ∀ a, (a.1 ∈ W ∨ (u a).1 ∈ W) → r (c a) a.1 = (u a).1)
    (outer : ∀ x, x ∉ W → ∀ i, r i x ≠ x →
      ∃ a, (a.1 = x ∨ (u a).1 = x) ∧ (a.1 ∈ W ∨ (u a).1 ∈ W) ∧ c a = i)
    (S : Finset G) (hs : ∀ a, Lists.Allowed S a.1 (u a).1)
    (hr : ∀ i x, Lists.Allowed S x (r i x)) :
    ∃ (d : Y × Fin n → Alphabet n) (q : Alphabet n → Y → Y),
      Measurable d ∧ (∀ i, Measurable (q i)) ∧ (∀ i, Involutive (q i)) ∧
      (∀ x, q 0 x = x) ∧ (∀ a, q (d a) a.1 = (u a).1) ∧
      (∀ i x, Lists.Allowed (S ∪ S.image (fun g => g⁻¹)) x (q i x)) ∧
      (∀ x ∈ W, ∀ i, q i x = r i x) ∧
      (∀ a, (a.1 ∈ W ∨ (u a).1 ∈ W) → d a = c a) ∧
      ∀ i x, r i x ≠ x → q i x = r i x := by
  let F : Set (E Y n) := {a | a.1 ∈ W ∨ (u a).1 ∈ W}
  have mF : MeasurableSet F := (mw.preimage measurable_fst).union (mw.preimage u.measurable.fst)
  obtain ⟨d,md,fixed,nz,proper⟩ := extend_edges u F mF c mc
  have exterior (i x y) (h : Fresh u F d i x y) : x ∉ W := by
    obtain ⟨a,ha,b,_,rfl,_⟩ := h
    intro hx
    apply ha
    cases b
    · exact .inl hx
    · exact .inr hx
  have reserved (a) (ha : a ∈ F) (b) :
      ¬ ∃ y, Fresh u F d (d a) (site u b a) y := by
    rintro ⟨_,z,hz,k,e,h,_⟩
    have eq := proper z hz a k b h e
    exact hz (eq.symm ▸ ha)
  have free (i x y) (h : Fresh u F d i x y) : r i x = x := by
    by_contra ne
    obtain ⟨a,inc,ha,eq⟩ := outer x (exterior i x y h) i ne
    rw [← eq,← fixed a ha] at h
    rcases inc with rfl|rfl
    · exact reserved a ha false ⟨y,h⟩
    · exact reserved a ha true ⟨y,h⟩
  refine ⟨d,merge u F d r,md,measurable_merge mF md proper mr,
    involutive_merge proper ir free,?_,?_,?_,?_,fixed,?_⟩
  · intro x
    have no : ¬ ∃ y, Fresh u F d 0 x y := by
      rintro ⟨_,a,ha,_,e,_⟩
      exact nz a ha e
    exact (original r no).trans (id0 x)
  · intro a
    by_cases ha : a ∈ F
    · exact (original r (reserved a ha false)).trans (by rw [fixed a ha]; exact linked a ha)
    · have h : Fresh u F d (d a) a.1 (u a).1 := ⟨a,ha,false,rfl,rfl,rfl⟩
      exact h.send proper r
  · intro i x
    by_cases h : ∃ y, Fresh u F d i x y
    · obtain ⟨y,hy⟩ := h
      rw [hy.send proper r]
      exact hy.allowed hs
    · rw [original r h]
      obtain ⟨g,hg,e⟩ := hr i x
      exact ⟨g,Finset.mem_union_left _ hg,e⟩
  · intro x hx i
    apply original
    rintro ⟨y,h⟩
    exact exterior i x y h hx
  · intro i x ne
    apply original
    rintro ⟨y,h⟩
    exact ne (free i x y h)

/-- The extension in the form needed for the array density argument. -/
theorem extend {n : ℕ} {Y G : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Group G] [MulAction G Y] (u : Rule Y n) (W : Set Y) (mw : MeasurableSet W)
    (c : Y × Fin n → Alphabet n) (mc : Measurable c) (r : Alphabet n → Y → Y)
    (mr : ∀ i, Measurable (r i)) (ir : ∀ i, Involutive (r i)) (id0 : ∀ x, r 0 x = x)
    (linked : ∀ a, (a.1 ∈ W ∨ (u a).1 ∈ W) → r (c a) a.1 = (u a).1)
    (outer : ∀ x, x ∉ W → ∀ i, r i x ≠ x →
      ∃ a, (a.1 = x ∨ (u a).1 = x) ∧ (a.1 ∈ W ∨ (u a).1 ∈ W) ∧ c a = i)
    (S : Finset G) (hs : ∀ a, Lists.Allowed S a.1 (u a).1)
    (hr : ∀ i x, Lists.Allowed S x (r i x)) :
    ∃ (d : Y × Fin n → Alphabet n) (q : Alphabet n → Y → Y) (T : Finset G),
      Measurable d ∧ (∀ i, Measurable (q i)) ∧ (∀ i, Involutive (q i)) ∧
      (∀ x, q 0 x = x) ∧ (∀ a, q (d a) a.1 = (u a).1) ∧
      (∀ i x, Lists.Allowed T x (q i x)) ∧ (∀ x ∈ W, ∀ i, q i x = r i x) ∧
      ∀ x ∈ W, ∀ j, d (x,j) = c (x,j) := by
  obtain ⟨d,q,md,mq,iq,h0,h,hT,hW,hc,_⟩ :=
    extend_all u W mw c mc r mr ir id0 linked outer S hs hr
  exact ⟨d,q,_,md,mq,iq,h0,h,hT,hW,fun x hx j => hc (x,j) (.inl hx)⟩

end Paper7.Patch
