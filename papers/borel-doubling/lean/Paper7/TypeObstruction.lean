import Paper7.TypeMonoid
import Paper7.TypePresentation
import Paper7.TypeTranslate
import Paper7.OrbitComparison

/-! # Paper 7, §§1.1 and 3.6. The algebraic order for the type of X₂

A remainder is allowed to be any finite labeled Borel set, and its
points need not lie in any invariant subset. Restricting a representative
of a proposed equality to the displayed summands gives an injection.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Types
variable {G X : Type} [Group G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

instance : Preorder (BorelType G X) where
  le a b := ∃ c, b = a + c
  le_refl a := ⟨0,(add_zero a).symm⟩
  le_trans := by
    rintro a b c ⟨d,rfl⟩ ⟨e,rfl⟩
    exact ⟨d+e,add_assoc _ _ _⟩

theorem le_iff (a b : BorelType G X) : a ≤ b ↔ ∃ c, b = a + c := Iff.rfl

def whole (G X : Type) [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] : BorelType G X := ofDisplay G (copies X 1)

/-- Multiplication by an integer records the number of copies. -/
theorem multiples (G X : Type) [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (k : ℕ) : k • whole G X = ofDisplay G (copies X k) := by
  induction k with
  | zero => rw [zero_smul,zero_eq]
  | succ k ih =>
    rw [succ_nsmul,ih,whole,add_eq]
    exact (eq_iff G _ _).mpr (join_copies G X k 1)

/-- A remainder in the order cannot remove collisions between the displayed copies. -/
theorem packs_of_le (hg : ∀ g : G, Measurable (fun x : X => g • x)) {i j : ℕ}
    (h : i • whole G X ≤ j • whole G X) : Packs G X i j := by
  obtain ⟨c,hc⟩ := (le_iff _ _).mp h
  obtain ⟨A,rfl⟩ := represent c
  rw [multiples,multiples,add_eq] at hc
  exact restrict hg A ((eq_iff G _ _).mp hc.symm)

end Paper7.Types

open Paper7.Arrays.Example (Γ)
open Paper7.Types
namespace Paper7.TreeGame

local instance treeStandard : StandardBorelSpace (X 2) := by
  let : MetricSpace (X 2) := TopologicalSpace.metrizableSpaceMetric _
  infer_instance

/-- Section 3.6. The two assertions about a single element in BBW26, Question 7.7. -/
theorem type_obstruction :
    (3 : ℕ) • whole (Γ 2) (X 2) = (2 : ℕ) • whole (Γ 2) (X 2) ∧
    ¬ (2 : ℕ) • whole (Γ 2) (X 2) ≤ whole (Γ 2) (X 2) := by
  have hg : ∀ g : Γ 2, Measurable (fun x : X 2 => g • x) :=
    fun g => (continuous_const_smul g).measurable
  have h := tree_upper 2
  constructor
  · rw [multiples,multiples]
    apply (eq_iff _ _ _).mpr
    obtain ⟨l,hf,hc,hb⟩ := h
    exact related_of_equiv hg ⟨l,hf,fun t => (hc.isClopen_fiber t).1.measurableSet,hb⟩
  · intro le
    exact no_packing (k := 1) (by decide) (packs_of_le hg (j := 1) (by simpa using le))

/-- No finite list of translations can implement the orbit bijection of §3.6. -/
theorem unbounded_moves (w : X 2 × Fin 2 ≃ᵐ X 2) (s : Finset (Γ 2)) :
    ∃ p : X 2 × Fin 2, ∀ g ∈ s, g • p.1 ≠ w p := by
  by_contra! h
  have hg : ∀ g : Γ 2, Measurable (fun x : X 2 => g • x) :=
    fun g => (continuous_const_smul g).measurable
  exact no_packing (k := 1) (by decide)
    (packs_of_moves hg (fun p => (w p,(0 : Fin 1))) (w.measurable.prodMk measurable_const)
      (fun _ _ e => w.injective (congrArg Prod.fst e)) s h)

end Paper7.TreeGame
