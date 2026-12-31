import Paper7.Matching
import Paper7.Lists
import Paper7.ScoreRouting
import Paper7.ThresholdGames
import Paper7.ThresholdBudget
import Paper7.Doubling
import Paper7.Ranks
import Paper7.ProbabilityInvariant

/-! # Paper 7. Examples and tests of the hypotheses -/

open Function Filter
namespace Paper7

namespace Arrays.Example
open Paper7.Flow

local instance (n : ℕ) : MeasurableSpace (T n) := borel (T n)
local instance (n : ℕ) : BorelSpace (T n) := ⟨rfl⟩

/-- The action in §4.1 supplies a nonempty example for the hypotheses
of Theorem B(a). We fix the Borel sigma algebra on the array space. -/
theorem array_no_probability (n : ℕ) :
    ¬ HasProbability (Γ n) (T n) := by
  let := countable n
  let : TopologicalSpace.MetrizableSpace (T n) := inferInstance
  exact no_probability (fun g => (continuous_const_smul g).measurable) (array_upper n).packs

open Pairing in
/-- The theorem applies to a concrete nonempty array space with nine
generators and the identity. -/
theorem array_two_matching :
    Nonempty (T 2) ∧ ∃ w : T 2 → Word (Alphabet 2), BorelChoice w ∧
      Involutive (fun x => eval (moves (step 2)) (w x) x) ∧
      (∀ x, (square (orbitGraph (step 2))).Adj x (eval (moves (step 2)) (w x) x)) ∧
      ∃ v : ℕ → T 2 → Word (Alphabet 2), (∀ k, IsLocallyConstant (v k)) ∧
        ∀ x, ∀ᶠ k in atTop, v k x = w x := by
  let : Nonempty (T 2) := nonempty 2 (by decide)
  obtain ⟨w,hb,_,hi,ha,hv⟩ := theoremB_a (step 2) (step_generates 2) (array_no_probability 2)
  exact ⟨inferInstance, w,hb,hi,ha,hv inferInstance⟩

/-- At zero source tags there is no possible array. -/
theorem zero_is_empty : IsEmpty (T 0) := by
  constructor
  intro y
  obtain ⟨a,_⟩ := (y.property 1 0).exists
  exact Fin.elim0 a.2

end Arrays.Example

namespace Lists

def naturals : Rays (fun x y : ℕ => y = x+1) where
  next := Nat.succ
  inj := Nat.succ_injective
  borel := measurable_of_countable _
  step _ := rfl
  height := id
  measurable_height := measurable_id
  rise _ := rfl
  prev x h := by
    cases x with
    | zero => exact (h rfl).elim
    | succ n => exact ⟨n,rfl⟩

example : ∃ b : ∀ k, Block (fun x y : ℕ => y = x+1) k, Stable b ∧ Bounded b :=
  rays_iff_lists.mp ⟨naturals⟩

/-- If no move is possible, the limiting ray conclusion must fail. -/
example : ¬ ∃ b : ∀ k, Block (fun _ _ : ℕ => False) k, Stable b ∧ Bounded b := by
  intro h
  obtain ⟨r⟩ := rays_iff_lists.mpr h
  exact r.step 0

end Lists

namespace Threshold

/-- The strict inequality in the median obstruction is necessary. -/
theorem equality_survives (n : ℕ) : ∃ b : ℤ → ℤ,
    (∀ t < -1, b t = 0) ∧ b 2 = b 1 ∧
    ∀ t, (n : ℤ)*b t ≤ (n+1 : ℤ)*b (t-1) + cutoff n 1 t :=
  ⟨fun t => if t < 0 then 0 else 1, fun _ h => ite_eq_left (by omega), rfl, boundary_step n⟩

end Threshold

/-- On a nonempty finite space, even one additional source tag is too many. -/
theorem finite_obstruction {G X : Type} [Group G] [MulAction G X]
    [MeasurableSpace X] [Fintype X] [Nonempty X] (n : ℕ) : ¬ Packs G X (n+1) n := by
  rintro ⟨l,_,_,hi⟩
  have h := Fintype.card_le_of_injective (dispatch l) hi
  have hp := Fintype.card_pos (α := X)
  simp only [Fintype.card_prod,Fintype.card_fin,mul_add,mul_one] at h
  omega

end Paper7
