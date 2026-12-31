import Paper7.TreeRadius
import Paper7.OrderSites

/-! # Paper 7, §13.3. One-step ray families

The only data at any vertex are a color, or no color. These depend on
the rooted type at the vertex, so the rule can be evaluated after any
rerooting. A predecessor is specified by the physical edge color, even
when several neighbors have the same rooted type. Neither direction
of the original arrow is preferred.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.UnitRay
variable {n : ℕ}

abbrev Rule (n : ℕ) := X n → Option (Palette n)

def next (p : Rule n) (x : X n) := (p x).elim x (fun i => turn i x)

def Start (p : Rule n) (x : X n) := p x ≠ none ∧ ∀ i, p (turn i x) ≠ some i

/-- The trace condition excludes doubly infinite paths and cycles. -/
structure Family (n : ℕ) where
  pick : Rule n
  borel : ∀ i, MeasurableSet {x | pick x = some i}
  edge : ∀ x i, pick x = some i → (star x).has i
  stays : ∀ x i, pick x = some i → pick (turn i x) ≠ none
  unique : ∀ x i j, pick (turn i x) = some i → pick (turn j x) = some j → i = j
  trace : ∀ x, pick x ≠ none → ∃ y k, Start pick y ∧ (next pick)^[k] y = x
  complete : ∀ x, ∃ g : Γ n, Start pick (g • x)

theorem step {p : Rule n} {x : X n} {i : Palette n} (h : p x = some i) :
    next p x = turn i x := by simp [next,h]

theorem fixed {p : Rule n} {x : X n} (h : p x = none) : next p x = x := by simp [next,h]

theorem incoming {p : Rule n} {x : X n} {i : Palette n} (h : p (turn i x) = some i) :
    next p (turn i x) = x := (step h).trans (invol i x)

/-- An injection never identifies two different positions on the
forward orbits of omitted points. This holds on physical vertices too. -/
theorem separate {V : Type} {f : V → V} (hf : Injective f) {a b : V}
    (ha : a ∉ range f) (hb : b ∉ range f) {j k : ℕ} (h : f^[j] a = f^[k] b) :
    a = b ∧ j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨h,rfl⟩
    | succ k =>
      rw [iterate_succ_apply'] at h
      exact (ha ⟨_,h.symm⟩).elim
  | succ j ih =>
    rw [iterate_succ_apply'] at h
    cases k with
    | zero => exact (hb ⟨_,h⟩).elim
    | succ k =>
      rw [iterate_succ_apply'] at h
      obtain ⟨he,hk⟩ := ih (hf h)
      exact ⟨he,congrArg Nat.succ hk⟩

namespace Family
variable (r : Family n)

theorem used : MeasurableSet {x | r.pick x ≠ none} := by
  have e : {x | r.pick x ≠ none} = ⋃ i, {x | r.pick x = some i} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion]
    cases r.pick x <;> simp
  rw [e]
  exact MeasurableSet.iUnion r.borel

theorem measurable : Measurable (next r.pick) := by
  intro s hs
  have e : next r.pick ⁻¹' s =
      (s \ {x | r.pick x ≠ none}) ∪ ⋃ i, {x | r.pick x = some i} ∩ (turn i ⁻¹' s) := by
    ext x
    cases h : r.pick x <;> simp [next,h]
  rw [e]
  exact (hs.diff r.used).union (MeasurableSet.iUnion fun i =>
    (r.borel i).inter (hs.preimage (continuous_turn i).measurable))

theorem continues {x : X n} (h : r.pick x ≠ none) : r.pick (next r.pick x) ≠ none := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
  rw [step hi]
  exact r.stays x i hi

theorem along {x : X n} (h : r.pick x ≠ none) (k : ℕ) :
    r.pick ((next r.pick)^[k] x) ≠ none := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact r.continues ih

theorem inj : Injective (next r.pick) := by
  intro x y e
  cases hx : r.pick x with
  | none =>
    rw [fixed hx] at e
    cases hy : r.pick y with
    | none => exact e.trans (fixed hy)
    | some i => exact (r.continues (by rw [hy]; simp) (e ▸ hx)).elim
  | some i =>
    cases hy : r.pick y with
    | none =>
      rw [fixed hy] at e
      exact (r.continues (by rw [hx]; simp) (e.symm ▸ hy)).elim
    | some j =>
      rw [step hx,step hy] at e
      have ij : i = j := r.unique (turn i x) i j (by rw [invol]; exact hx)
        (by rw [e,invol]; exact hy)
      subst j
      exact (invol i).injective e

theorem start_iff (x : X n) : Start r.pick x ↔ x ∉ range (next r.pick) := by
  constructor
  · rintro ⟨hx,hn⟩ ⟨y,he⟩
    cases hy : r.pick y with
    | none => exact hx (((fixed hy).symm.trans he) ▸ hy)
    | some i =>
      rw [step hy] at he
      exact hn i (by rw [← he,invol]; exact hy)
  · intro h
    exact ⟨fun he => h ⟨_,fixed he⟩,fun i hi => h ⟨_,incoming hi⟩⟩

theorem compression : Within n 1 (next r.pick) := by
  refine ⟨r.measurable,r.inj,?_,?_⟩
  · intro x
    obtain ⟨g,hg⟩ := r.complete x
    exact ⟨g,(r.start_iff _).mp hg⟩
  · intro x
    cases h : r.pick x with
    | none => exact ⟨[],by simp,by simp [fixed h]⟩
    | some i => exact ⟨[i],by simp,by simp [step h]⟩

end Family
end Paper7.TreeGame.UnitRay
