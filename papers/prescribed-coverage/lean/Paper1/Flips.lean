import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.CoprodI

/-!
# Paper 1: the free product of two-element groups (Section 9.4)
-/

namespace Paper1

/-- **The free product of one two-element group per index** (proof of Proposition 9.4). -/
abbrev Flips (I : Type*) := Monoid.CoprodI fun _ : I => Multiplicative (ZMod 2)

namespace Flips

variable {I : Type*}

/-- The nonidentity element of the factor with the index `i`. -/
def of (i : I) : Flips I :=
  Monoid.CoprodI.of (M := fun _ : I => Multiplicative (ZMod 2)) (i := i) (Multiplicative.ofAdd 1)

theorem of_mul_of (i : I) : of i * of i = 1 := by
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [of, ← map_mul, h, map_one]

theorem of_inv (i : I) : (of i)⁻¹ = of i := inv_eq_of_mul_eq_one_right (of_mul_of i)

theorem zmod_two (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  revert x
  decide

/-- Every element is a product of generators. -/
theorem induction_on {p : Flips I → Prop} (g : Flips I) (one : p 1) (of : ∀ i, p (of i))
    (mul : ∀ g h, p g → p h → p (g * h)) : p g := by
  refine Monoid.CoprodI.induction_on (motive := p) g one (fun i x => ?_) fun x y => mul x y
  rcases zmod_two x with rfl | rfl
  · rw [map_one]
    exact one
  · exact of i

variable {G : Type*} [Group G]

/-- An element of order at most two gives a homomorphism of the two-element group. -/
def twoHom (g : G) (hg : g * g = 1) : Multiplicative (ZMod 2) →* G where
  toFun x := if x = 1 then 1 else g
  map_one' := if_pos rfl
  map_mul' x y := by
    have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases zmod_two x with rfl | rfl <;> rcases zmod_two y with rfl | rfl
    · simp
    · simp [h1]
    · simp [h1]
    · simp [h1, h2, hg]

/-- Involutions give a homomorphism of the free product. -/
def lift (f : I → G) (hf : ∀ i, f i * f i = 1) : Flips I →* G :=
  Monoid.CoprodI.lift fun i => twoHom (f i) (hf i)

theorem lift_of (f : I → G) (hf : ∀ i, f i * f i = 1) (i : I) : lift f hf (of i) = f i := by
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rw [lift, of, Monoid.CoprodI.lift_of]
  change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then 1 else f i) = f i
  exact if_neg h1

/-- A homomorphism is determined by the generators. -/
theorem hom_ext {φ ψ : Flips I →* G} (h : ∀ i, φ (of i) = ψ (of i)) : φ = ψ :=
  MonoidHom.ext fun g => induction_on (p := fun g => φ g = ψ g) g (by rw [map_one, map_one]) h
    fun g g' h1 h2 => by rw [map_mul, map_mul, h1, h2]

instance [Countable I] : Countable (Flips I) := by
  have h : Function.Surjective fun l : List I => (l.map of).prod := fun g => by
    refine induction_on (p := fun g => ∃ l : List I, (l.map of).prod = g) g ⟨[], rfl⟩
      (fun i => ⟨[i], by simp⟩) ?_
    rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
    exact ⟨l ++ l', by simp⟩
  exact h.countable

end Flips

end Paper1
