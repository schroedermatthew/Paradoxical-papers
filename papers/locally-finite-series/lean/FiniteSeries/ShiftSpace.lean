import FiniteSeries.Coding
import FiniteSeries.Clopen

/-! # §6.3. The universal compact shift and transfer of a supplied continuous code -/

noncomputable section
namespace FiniteSeries.Coding
open Set Topology TopologicalSpace
variable {G : Type} [Group G] [Countable G]

theorem shift_properties :
    CompactSpace (Config G) ∧ MetrizableSpace (Config G) ∧
    ZeroDimensionalSpace (Config G) ∧ SecondCountableTopology (Config G) ∧
    (∀ x : Config G, shift 1 x = x) ∧
    (∀ (a b : G) x, shift (a*b) x = shift a (shift b x)) ∧
    (∀ g : G, Continuous (shift g)) := by
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,?_,?_,?_⟩
  · intro x
    funext i
    simp [shift]
  · intro a b x
    funext i
    simp [shift,mul_assoc]
  intro g
  exact continuous_pi fun i => continuous_apply (g⁻¹*i)

theorem tail_count (x : ℕ → Bool) (n : ℕ) :
    {y : ℕ → Bool | ∀ k ≥ n, x k = y k}.ncard = 2^n := by
  let f (v : Fin n → Bool) (k : ℕ) := if h : k < n then v ⟨k,h⟩ else x k
  have i : Function.Injective f := by
    intro a b e
    funext j
    simpa [f,j.isLt] using congrFun e j.val
  have e : {y : ℕ → Bool | ∀ k ≥ n, x k = y k} = Set.range f := by
    ext y
    constructor
    · intro h
      refine ⟨fun j => y j.val,?_⟩
      funext k
      by_cases l : k < n
      · simp [f,l]
      simp [f,l,h k (by omega)]
    rintro ⟨v,rfl⟩ k l
    simp [f,show ¬ k < n by omega]
  rw [e,Set.ncard_range_of_injective i]
  simp [Nat.card_eq_fintype_card]

/-- The coding statement in §6.3 is used here as a conditional comparison.
The proofs of the mixed-group theorems are independent of it. -/
theorem continuous_transfer {X : Type} [MeasurableSpace X]
    [MulAction G X] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (c : Config G → ℕ → Bool) (m : Continuous c) (i : Function.Injective c)
    (classification : ∀ u v, (∃ g, shift g u = v) ↔
      ∃ n : ℕ, ∀ k ≥ n, c u k = c v k) : Hyperfinite G X :=
  transfer _ m.measurable i classification

#print axioms shift_properties
#print axioms tail_count
#print axioms continuous_transfer

end FiniteSeries.Coding
