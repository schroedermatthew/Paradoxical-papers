import Paper10.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Ring

/-!
# Paper 10: the graph of the powers of a map (Section 3)

`T` is an invertible measure-preserving Borel transformation without periodic points, and `powerGraph T r` joins `x` to `T ^ j x` for
`1 ≤ j ≤ r`. The file contains the integer powers of `T`, the edges and components of this graph, and the first part of the proof of
Proposition 3: condition (2) holds with the constant `1 / r`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X} {x y : X} {r : ℕ}

theorem measurable_zpow (T : X ≃ᵐ X) (k : ℤ) : Measurable ⇑((T.toEquiv : Equiv.Perm X) ^ k) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact measurable_id
  | succ n ih => rw [zpow_add, zpow_one]; exact ih.comp T.measurable
  | pred n ih => rw [zpow_sub, zpow_one]; exact ih.comp T.symm.measurable

/-- The power `T ^ k` of an invertible Borel map, for an integer `k`. -/
def power (T : X ≃ᵐ X) (k : ℤ) : X ≃ᵐ X where
  toEquiv := (T.toEquiv : Equiv.Perm X) ^ k
  measurable_toFun := measurable_zpow T k
  measurable_invFun := by
    change Measurable ⇑((T.toEquiv : Equiv.Perm X) ^ k)⁻¹
    rw [← zpow_neg]; exact measurable_zpow T (-k)

@[simp] theorem power_zero : power T 0 x = x := rfl

@[simp] theorem power_one : power T 1 x = T x := by
  change ((T.toEquiv : Equiv.Perm X) ^ (1 : ℤ)) x = T x
  rw [zpow_one]; rfl

theorem power_add (a b : ℤ) (x : X) : power T (a + b) x = power T a (power T b x) := by
  change ((T.toEquiv : Equiv.Perm X) ^ (a + b)) x = _
  rw [zpow_add]; rfl

theorem power_congr {a b : ℤ} (h : a = b) : power T a x = power T b x := by rw [h]

theorem power_natCast (n : ℕ) (x : X) : power T n x = T^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, power_add, power_one, ih, iterate_succ_apply]

theorem power_neg_power (k : ℤ) (x : X) : power T (-k) (power T k x) = x := by rw [← power_add, neg_add_cancel, power_zero]

theorem power_power_neg (k : ℤ) (x : X) : power T k (power T (-k) x) = x := by rw [← power_add, add_neg_cancel, power_zero]

theorem power_eq_iff {k : ℤ} : power T k x = y ↔ power T (-k) y = x :=
  ⟨fun h => h ▸ power_neg_power k x, fun h => h ▸ power_power_neg k y⟩

theorem measurePreserving_power (hT : MeasurePreserving T μ μ) (k : ℤ) : MeasurePreserving (power T k) μ μ := by
  induction k using Int.induction_on with
  | zero => exact MeasurePreserving.id μ
  | succ n ih =>
    rw [show ⇑(power T (n + 1)) = power T n ∘ T from funext fun x => by rw [comp_apply, power_add, power_one]]
    exact ih.comp hT
  | pred n ih =>
    rw [show ⇑(power T (-n - 1)) = power T (-n) ∘ T.symm from funext fun x => by rw [comp_apply, sub_eq_add_neg, power_add]; rfl]
    exact ih.comp hT.symm

/-- `T` has no periodic points. -/
def Aperiodic (T : X ≃ᵐ X) : Prop := ∀ x, ∀ n : ℕ, 0 < n → T^[n] x ≠ x

theorem Aperiodic.eq_zero (h : Aperiodic T) {k : ℤ} (hk : power T k x = x) : k = 0 := by
  by_contra h0
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact h x n (by omega) (by rwa [power_natCast] at hk)
  · exact h x n (by omega) (by rw [← power_natCast]; exact power_eq_iff.2 hk)

theorem Aperiodic.inj (h : Aperiodic T) {a b : ℤ} (hab : power T a x = power T b x) : a = b := by
  have h1 : power T (-b + a) x = x := by rw [power_add, hab, power_neg_power]
  have := h.eq_zero h1
  omega

/-- The graph that joins `x` to `T ^ j x` for `1 ≤ j ≤ r`. -/
def powerGraph (T : X ≃ᵐ X) (r : ℕ) : SimpleGraph X := SimpleGraph.fromRel fun x y => ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ T^[j] x = y

/-- The edges in terms of the integer powers. -/
theorem powerGraph_adj (h : Aperiodic T) : (powerGraph T r).Adj x y ↔ ∃ k : ℤ, k ≠ 0 ∧ |k| ≤ r ∧ power T k x = y := by
  rw [powerGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩⟩
    · exact ⟨j, by omega, by rw [abs_of_nonneg (by omega)]; exact_mod_cast h2, by rwa [power_natCast]⟩
    · exact ⟨-j, by omega, by rw [abs_neg, abs_of_nonneg (by omega)]; exact_mod_cast h2,
        power_eq_iff.1 (by rwa [power_natCast])⟩
  · rintro ⟨k, h1, h2, h3⟩
    refine ⟨fun h4 => h1 (h.eq_zero (h3.trans h4.symm)), ?_⟩
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [abs_of_nonneg (by omega)] at h2
      exact .inl ⟨n, by omega, by exact_mod_cast h2, by rwa [power_natCast] at h3⟩
    · rw [abs_neg, abs_of_nonneg (by omega)] at h2
      exact .inr ⟨n, by omega, by exact_mod_cast h2, by rw [← power_natCast]; exact power_eq_iff.2 h3⟩

theorem isPartialIso_of_equiv (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) : IsPartialIso μ e.toEquiv.toPartialEquiv where
  source := MeasurableSet.univ
  preimage B hB := MeasurableSet.univ.inter (e.measurable hB)
  image B _ hB := e.measurableEmbedding.measurableSet_image.2 hB
  measure_image B _ hB := by
    have h1 : e ⁻¹' (e '' B) = B := preimage_image_eq B e.injective
    have h2 := he.measure_preimage (e.measurableEmbedding.measurableSet_image.2 hB).nullMeasurableSet
    rw [h1] at h2
    exact h2.symm

/-- The graph is given by the maps `T, T ^ 2, …, T ^ r`, repeated periodically. -/
theorem powerGraph_isGivenBy (hT : MeasurePreserving T μ μ) (h : Aperiodic T) (hr : 0 < r) :
    IsGivenBy (powerGraph T r) μ fun i => (power T ((i % r + 1 : ℕ) : ℤ)).toEquiv.toPartialEquiv where
  iso i := isPartialIso_of_equiv _ (measurePreserving_power hT _)
  adj_iff x y := by
    rw [powerGraph, SimpleGraph.fromRel_adj]
    have h1 : ∀ x y, (∃ i, x ∈ ((power T ((i % r + 1 : ℕ) : ℤ)).toEquiv.toPartialEquiv).source ∧
        (power T ((i % r + 1 : ℕ) : ℤ)).toEquiv.toPartialEquiv x = y) ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ T^[j] x = y := by
      intro x y
      constructor
      · rintro ⟨i, -, h2⟩
        exact ⟨i % r + 1, by omega, Nat.mod_lt i hr, by rw [← power_natCast]; exact h2⟩
      · rintro ⟨j, h2, h3, h4⟩
        refine ⟨j - 1, mem_univ _, ?_⟩
        have h5 : (j - 1) % r + 1 = j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        change power T (((j - 1) % r + 1 : ℕ) : ℤ) x = y
        rw [h5, power_natCast, h4]
    rw [exists_or, h1 x y, h1 y x]
    refine and_iff_right_of_imp ?_
    rintro (⟨j, h2, -, h3⟩ | ⟨j, h2, -, h3⟩) rfl
    · exact h x j h2 h3
    · exact h x j h2 h3

theorem powerGraph_finite (h : Aperiodic T) (x : X) : ((powerGraph T r).neighborSet x).Finite := by
  refine ((finite_Icc (-(r : ℤ)) r).image fun k => power T k x).subset fun y hy => ?_
  obtain ⟨k, -, h2, h3⟩ := (powerGraph_adj h).1 hy
  exact ⟨k, abs_le.1 h2, h3⟩

/-- Every vertex has the degree `2 r`. -/
theorem powerGraph_deg (h : Aperiodic T) (x : X) : deg (powerGraph T r) x = 2 * r := by
  have h1 : (powerGraph T r).neighborSet x = (fun k => power T k x) '' (((Finset.Icc (-(r : ℤ)) r).erase 0 : Finset ℤ) : Set ℤ) := by
    ext y
    rw [SimpleGraph.mem_neighborSet, powerGraph_adj h]
    simp only [Finset.coe_erase, Finset.coe_Icc, mem_image, mem_sdiff, mem_Icc, mem_singleton_iff, abs_le]
    exact exists_congr fun k => by tauto
  rw [deg, h1, ncard_image_of_injective _ fun a b hab => h.inj hab, ncard_coe_finset, Finset.card_erase_of_mem (by simp), Int.card_Icc]
  omega

/-- The components of the graph are the orbits of `T`. -/
theorem powerGraph_reachable (h : Aperiodic T) (hr : 0 < r) : (powerGraph T r).Reachable x y ↔ ∃ k : ℤ, power T k x = y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨0, rfl⟩
    | cons e _ ih =>
      obtain ⟨k, -, -, h1⟩ := (powerGraph_adj h).1 e
      obtain ⟨l, h2⟩ := ih
      exact ⟨l + k, by rw [power_add, h1, h2]⟩
  · rintro ⟨k, rfl⟩
    have h1 : ∀ z, (powerGraph T r).Adj z (T z) := fun z =>
      (powerGraph_adj h).2 ⟨1, one_ne_zero, by rw [abs_one]; exact_mod_cast hr, power_one⟩
    induction k using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.refl x
    | succ n ih =>
      have h2 := h1 (power T n x)
      rw [← power_one (T := T), ← power_add, add_comm] at h2
      exact ih.trans h2.reachable
    | pred n ih =>
      have h2 := h1 (power T (-n - 1) x)
      rw [← power_one (T := T), ← power_add, add_sub_cancel] at h2
      exact ih.trans h2.symm.reachable

end Paper10
