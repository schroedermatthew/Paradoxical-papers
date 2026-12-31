import Mathlib.Algebra.BigOperators.Field
import LampQueries.Probability

/-! # §3. Conditioning on a finite-valued observation -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Law

variable {α β γ : Type} [Fintype α] (p : Law α)

def within (Y : α → β) (u : α → Prop) (b : β) :=
  p.prob (fun i => Y i = b ∧ u i)

/-- Averaging the conditional probabilities restores the original probability. -/
theorem total_probability (Y : α → β) (u : α → Prop) :
    p.avg (fun i => p.within Y u (Y i) / p.mass Y (Y i)) = p.prob u := by
  unfold avg within
  simp only [prob,sum_div,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases e : u j
  · trans p.mass Y (Y j) * (p.w j / p.mass Y (Y j))
    · conv_rhs => lhs; unfold mass prob
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases h : Y i = Y j
      · simp [e,h]
      · simp [h,Ne.symm h]
    rw [ite_eq_left e,mul_div_cancel₀ _ (p.mass_pos Y j).ne']
  · simp [e]

/-- Sum probabilities for disjoint tests by swapping the two finite sums. -/
theorem disjoint_bound {ι : Type} (s : Finset ι) (v : ι → α → Prop) (u : α → Prop)
    (sub : ∀ i ∈ s, ∀ j, v i j → u j)
    (inj : ∀ i ∈ s, ∀ k ∈ s, ∀ j, v i j → v k j → i = k) :
    ∑ i ∈ s, p.prob (v i) ≤ p.prob u := by
  unfold prob
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases e : ∃ i ∈ s, v i j
  · obtain ⟨i,hi,a⟩ := e
    rw [sum_eq_single_of_mem i hi,ite_eq_left a,ite_eq_left (sub _ hi _ a)]
    intro k hk ne
    exact ite_eq_right fun b => ne (inj _ hk _ hi _ b a)
  · push Not at e
    rw [sum_eq_zero (fun i hi => ite_eq_right (e i hi))]
    split
    · exact (p.pos _).le
    · exact le_rfl

/-- Refining the observation to (Y,Z). -/
def pair (Y : α → β) (Z : α → γ) (i : α) := (Y i,Z i)

/-- A conditional probability cannot exceed one. -/
theorem ratio_le_one (Y : α → β) (Z : α → γ) (i : α) :
    p.mass (pair Y Z) (pair Y Z i) / p.mass Y (Y i) ≤ 1 :=
  (div_le_one (p.mass_pos Y i)).mpr
    (p.mass_refine _ _ (fun _ _ e => congrArg Prod.fst e) i)

end LampQueries.Law
