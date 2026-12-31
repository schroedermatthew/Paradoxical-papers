import Mathlib.Algebra.Order.Ring.Int
import Paper7.AutoCertificates
import Paper7.AutoIntervals

/-!
# Paper 7, §9.1. Concrete checks

Test the full construction on the compact array actions of §4.1, and
the component order on two disjoint rays in the integers. A finite
nonempty space cannot realize the infinite-orbit conclusion.
-/

noncomputable section

namespace Paper7.Auto.Examples

open Arrays.Example

section Arrays

local instance (n : ℕ) : MeasurableSpace (T n) := borel (T n)
local instance (n : ℕ) : BorelSpace (T n) := ⟨rfl⟩

/-- The actual compact array action has the four-step automorphism, the
finite orders and simultaneous Baire-one words for both directions. -/
theorem arrays (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (T n) ∧ (∃ F : T n ≃ᵐ T n, FourStep (step n) F ∧
      WordChoice (step n) 4 F ∧ WordChoice (step n) 4 F.symm) ∧
    FiniteOrders (orbitGraph (X := T n) (step n)) := by
  let := countable n
  let : Nonempty (T n) := nonempty n hn
  let : TopologicalSpace.MetrizableSpace (T n) := inferInstance
  have h : ¬ Flow.HasProbability (Γ n) (T n) :=
    probability_criterion.mpr ⟨n,(array_upper n).packs⟩
  obtain ⟨⟨F,hF⟩,ho⟩ := theoremB_c (step n) (step_generates n) h
  have hs : ∀ i, ∃ j, step n j = (step n i)⁻¹ :=
    fun i => ⟨i,eq_inv_of_mul_eq_one_left (step_mul_self n i)⟩
  exact ⟨inferInstance,⟨F,hF,hF.word_choices hs⟩,ho⟩

end Arrays

/-- Two rays, from zero towards the positive integers and from minus
one towards the negative integers. -/
def rays : Ranked Bool ℤ where
  g i := Equiv.addRight (if i then 1 else -1)
  a x := decide (0 ≤ x)
  r x := x.natAbs
  hr := by
    intro x
    simp [Pairing.parent]
    split <;> omega

theorem ray_order : ComponentOrder (Meet.graph rays.f) rays.tree.next :=
  rays.tree.component_order (measurable_of_countable _)

theorem ray_orbits (x : ℤ) :
    (Set.range fun n : ℕ => rays.tree.next^[n] x).Infinite := rays.tree.infinite_orbit x

theorem ray_split : ¬ Meet rays.tree.next 0 (-1) := by
  intro h
  have h' := h.lift rays.tree.next_meet
  have pos (n : ℕ) : rays.f^[n] 0 = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      simp [Ranked.f,Pairing.parent,rays]
  have neg (n : ℕ) : rays.f^[n] (-1) = -(n:ℤ)-1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      simp [Ranked.f,Pairing.parent,rays]
      omega
  obtain ⟨m,n,he⟩ := h'
  change rays.f^[m] 0 = rays.f^[n] (-1) at he
  rw [pos,neg] at he
  omega

theorem finite_impossible {G X I : Type} [Group G] [MulAction G X] [Finite X] [Nonempty X]
    [MeasurableSpace X] [TopologicalSpace X] (s : I → G) :
    ¬ ∃ F : X ≃ᵐ X, FourStep s F := by
  rintro ⟨F,h⟩
  exact h.infinite_orbits (Classical.arbitrary X) (Set.toFinite _)

end Paper7.Auto.Examples

