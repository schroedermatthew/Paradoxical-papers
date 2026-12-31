import Paper7.Amplification
import Paper7.ArrayExample
import Paper7.PairTheoremB

/-! # Paper 7, §§1.1, 4.1 and 8.1. Consequences on compact actions and arrays -/

open Function Filter
namespace Paper7

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] {i j n : ℕ}

/-- Adding unchanged labels gives the adjacent bijections above the threshold.
Composing them gives the full positive part of the packing relation. -/
theorem ClopenEquiv.above (h : ClopenEquiv G X (n+1) n) (hi : n ≤ i) (hj : n ≤ j) :
    ClopenEquiv G X i j := by
  have adj : ∀ m ≥ n, ClopenEquiv G X (m+1) m := by
    intro m hm
    induction hm with
    | refl => exact h
    | step _ ih => exact ih.add_one
  have chain : ∀ m ≥ n, ClopenEquiv G X m n := by
    intro m hm
    induction hm with
    | refl => exact ClopenEquiv.refl G X _
    | step he ih => exact (adj _ he).trans ih
  exact (chain i hi).trans (chain j hj).symm

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The complete packing relation from the two clauses of (1). -/
theorem packing_relation (h : ClopenEquiv G X (n+1) n)
    (hex : ∀ k, 1 ≤ k → k < n → ¬ Packs G X (k+1) k) (hj : 1 ≤ j) :
    Packs G X i j ↔ i ≤ j ∨ n ≤ j := by
  constructor
  · intro hp
    by_contra! he
    exact hex j hj he.2 (hp.restrict he.1)
  · rintro (hle | hn)
    · exact (ClopenEquiv.refl G X j).packs.restrict hle
    · exact (h.above (i := max i n) (le_max_right _ _) hn).packs.restrict (le_max_left _ _)

/-- In particular the least positive doubling count is n. -/
theorem doubling_threshold (h : ClopenEquiv G X (n+1) n)
    (hex : ∀ k, 1 ≤ k → k < n → ¬ Packs G X (k+1) k) (hj : 1 ≤ j) :
    Packs G X (2*j) j ↔ n ≤ j := by
  rw [packing_relation h hex hj]
  omega

namespace Arrays.Example
open Pairing

abbrev T (n : ℕ) := Space (step n) n

instance hausdorff (n : ℕ) : T2Space (T n) := by
  let := countable n
  infer_instance

/-- §4.1. Equation (1), positive part, with the precise alphabet and group. -/
theorem array_upper (n : ℕ) : ClopenEquiv (Γ n) (T n) (n+1) n :=
  (rearrangement (n := n) (step n)).symm

theorem array_equivalence (hi : n ≤ i) (hj : n ≤ j) :
    ClopenEquiv (Γ n) (T n) i j := (array_upper n).above hi hj

/-- At n = 2, four copies really do fit into two, on a nonempty space. -/
theorem four_into_two : Nonempty (T 2) ∧ ClopenEquiv (Γ 2) (T 2) 4 2 :=
  ⟨nonempty 2 (by decide), array_equivalence (by decide) le_rfl⟩

/-- §8.1. Two-step matching with Baire-one word choice on the array space. -/
theorem array_pairing (n : ℕ) :
    ∃ w : T n → Word (Alphabet n), (∃ v : ℕ → T n → Word (Alphabet n),
        (∀ m, IsLocallyConstant (v m)) ∧ ∀ x, ∀ᶠ m in atTop, v m x = w x) ∧
      Involutive (fun x => eval (moves (step n)) (w x) x) ∧
      ∀ x, eval (moves (step n)) (w x) x ≠ x :=
  theoremB_a_baire (step n) (step_generates n) (fun g => continuous_const_smul g) (array_upper n)

end Arrays.Example
end Paper7
