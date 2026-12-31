import Mathlib.Algebra.Group.Pi.Units
import Paper5.BoundaryMap
import Paper5.BoundaryExample
import Paper5.BoundaryPieces
import Paper5.ChargeFree

/-!
# The common models of Theorem C

The free auxiliary action can carry charges in several rings at once.
We obtain the lower bound directly whenever the group orders are units
modulo the desired period. The other conclusions require only the rational
charge, with the remaining divisibility kept as a separate hypothesis.
-/

noncomputable section

namespace Paper5

open TopologicalSpace

variable {Γ X Y R : Type*} [Group Γ] [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [TopologicalSpace Y] [CompactSpace Y] [MulAction Γ Y]
    [ContinuousConstSMul Γ Y] [CommRing R]

namespace Scale

open Paper4

variable [Countable Γ] (φ : Base →* Γ) (hφ : Function.Injective φ)

local instance shift (Γ C : Type*) [Group Γ] : MulAction Γ (Γ → C) := shiftAction Γ C

local instance shiftSmul (Γ C : Type*) [Group Γ] : SMul Γ (Γ → C) := (shift Γ C).toSMul

local instance shiftCont {C : Type*} [TopologicalSpace C] : ContinuousConstSMul Γ (Γ → C) :=
  ⟨fun g => continuous_pi fun t => continuous_apply (g⁻¹ * t)⟩

omit [Countable Γ] in
theorem common_charge (ν : Charge Γ Y R) [Nonempty Y] :
    Nonempty (Charge Γ (common φ hφ Y) R) := by
  obtain ⟨μ⟩ := compact_charge φ hφ
  let c : Γ → Y := fun _ => Classical.arbitrary Y
  exact ⟨((μ.map (Int.castRingHom R)).pair ν).pair ((Charge.fixedPoint (Γ := Γ) c fun _ => rfl).map (Int.castRingHom R))⟩

omit [CompactSpace Y] [Countable Γ] in
theorem upper_bound (n : ℕ) :
    period Γ (common φ hφ Y × endFactor φ hφ n) ∣ n + 1 := by
  let p : C(common φ hφ Y × endFactor φ hφ n, ends (Basis n)) :=
    ⟨fun z => evaluate z.2, continuous_evaluate.comp continuous_snd⟩
  have h := Boundary.equidecomp_of_map (φ.comp (inclusion n)) p
    (fun g z => eval_equivariant g z.2)
  rw [← Int.natCast_dvd_natCast]
  convert h.dvd using 1
  simp [Basis]
  omega

omit [Countable Γ] in
theorem exact_bound [Nonempty Y] (n : ℕ) (ν : Charge Γ Y (ZMod (n+1))) :
    period Γ (common φ hφ Y × endFactor φ hφ n) = n+1 := by
  obtain ⟨μ⟩ := common_charge φ hφ ν
  obtain ⟨η⟩ := end_charge φ hφ n
  exact Nat.dvd_antisymm (upper_bound φ hφ n) (μ.pair η).zmod_dvd_period

/-- Simultaneously retain the rational charge and a modular charge for
every modulus in which all the finite element orders are units. -/
abbrev Admissible (Γ : Type*) [Group Γ] := {n : ℕ // OrdersInvertible Γ (ZMod (n + 1))}

abbrev Coefficients (Γ : Type*) [Group Γ] :=
  ℚ × (∀ i : Admissible Γ, ZMod (i.val + 1))

theorem invertible_orders (Γ : Type*) [Group Γ] : OrdersInvertible Γ (Coefficients Γ) := by
  intro g hg
  rw [Prod.isUnit_iff]
  refine ⟨?_, Pi.isUnit_iff.mpr ?_⟩
  · change IsUnit (orderOf g : ℚ)
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (orderOf_pos_iff.mpr hg).ne')
  · intro i
    exact i.property g hg

/-- The clauses that hold independently of the lower bound on the period. -/
def conclusions (Γ Z : Type*) [Group Γ] [TopologicalSpace Z] [MulAction Γ Z]
    [ContinuousConstSMul Γ Z] : Prop :=
  Paper1.IsCantor Z ∧ (∀ (g : Γ) (z : Z), g • z = z → g = 1) ∧
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
    (Equidecomp Γ Z i j ↔ (period Γ Z : ℤ) ∣ (j : ℤ) - i)) ∧
  ∀ m : ℕ, 2 ≤ m → ∃ (s : Fin m × Bool → Γ) (P : Fin m × Bool → Set Z),
    IsSolution Set.univ Prod.fst s P ∧ ∀ t, (P t).Nonempty ∧ (IsOpen (P t) ∨ IsClosed (P t))

omit [Countable Γ] in
theorem conclusions_of_map [Paper1.IsCantor X]
    (hf : ∀ (g : Γ) (x : X), g • x = x → g = 1)
    (p : C(X, Word Bool)) (he : ∀ g x, p (φ g • x) = g • p x) : conclusions Γ X :=
  ⟨inferInstance, hf, fun _ _ hi hj => (fits_of_map φ p he).classify hi hj,
    fun _ hm => two_per_copy φ p he hm⟩

section Models

variable [Paper1.IsCantor Y]

theorem common_conclusions (hf : ∀ (g : Γ) (y : Y), g • y = y → g = 1) :
    conclusions Γ (common φ hφ Y) := by
  let _ : Paper1.IsCantor (common φ hφ Y) := isCantor_prod_shift Γ (compactFactor φ hφ × Y) Y
  exact conclusions_of_map φ (fun g z h => hf g z.1.2 (congrArg (fun p => p.1.2) h))
    ⟨fun z => evaluate z.1.1, continuous_evaluate.comp (continuous_fst.comp continuous_fst)⟩
    (fun g z => eval_equivariant g z.1.1)

theorem end_conclusions (hf : ∀ (g : Γ) (y : Y), g • y = y → g = 1) (n : ℕ) :
    conclusions Γ (common φ hφ Y × endFactor φ hφ n) := by
  let _ := (common_conclusions φ hφ hf).1
  let _ := isCantor_prod_left (common φ hφ Y) (endFactor φ hφ n)
  exact conclusions_of_map φ (fun g z h => hf g z.1.1.2 (congrArg (fun p => p.1.1.2) h))
    ⟨fun z => evaluate z.1.1.1,
      continuous_evaluate.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))⟩
    (fun g z => eval_equivariant g z.1.1.1)

end Models

universe u

/-- Theorem C for every admissible modulus at once, and the common Borel
models, comparison and piece counts for all moduli. In the general
finite case the only remaining bound is `n + 1 ∣ period Γ Z`. -/
theorem common_family {Γ : Type u} [Group Γ] [Countable Γ] [Infinite Γ]
    (φ : Base →* Γ) (hφ : Function.Injective φ) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : Paper1.IsCantor Y)
        (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : MulAction Γ Y)
        (_ : ContinuousConstSMul Γ Y),
      conclusions Γ (common φ hφ Y) ∧ period Γ (common φ hφ Y) = 0 ∧
      ∀ n : ℕ, conclusions Γ (common φ hφ Y × endFactor φ hφ n) ∧
        (period Γ (common φ hφ Y × endFactor φ hφ n) ∣ n + 1) ∧
        (OrdersInvertible Γ (ZMod (n+1)) →
          period Γ (common φ hφ Y × endFactor φ hφ n) = n + 1) ∧
        ∃ e : common φ hφ Y ≃ᵐ (common φ hφ Y × endFactor φ hφ n),
          ∀ (g : Γ) z, e (g • z) = g • e z := by
  obtain ⟨Y, _, _, _, _, free, ⟨ν⟩⟩ := lemma4 (invertible_orders Γ)
  let _ : MeasurableSpace Y := borel _
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨μ⟩ := common_charge φ hφ (ν.map (RingHom.fst _ _))
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    common_conclusions φ hφ free, μ.infinite_period, fun n => ⟨end_conclusions φ hφ free n,
      upper_bound φ hφ n, ?_, ?_⟩⟩
  · intro hn
    let i : Admissible Γ := ⟨n, hn⟩
    exact exact_bound φ hφ n (ν.map ((Pi.evalRingHom _ i).comp (RingHom.snd _ _)))
  · obtain ⟨e, he⟩ := absorb_end (Y := Y) φ hφ n
    exact ⟨e, he⟩

end Scale
end Paper5
