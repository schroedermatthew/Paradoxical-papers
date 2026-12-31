import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Sections 4 and 6. Compact sets of parameters

Fixing a finite prefix leaves a product of finite sets for the tail bounded
by the waiting function. In contrast, requiring only divisibility of each
digit leaves enough choices to escape every countable union of compact sets.
-/

open Filter

namespace OccasionalBounds

/-- Theorem B, final assertion. At a fixed point the unsuccessful parameters
are a countable union of compact sets in the product of discrete spaces. -/
theorem isSigmaCompact_eventuallyLE (l : ℕ → ℕ) :
    IsSigmaCompact {v : ℕ → ℕ | ∀ᶠ n in atTop, v n ≤ l n} := by
  let digits (p : Σ m : ℕ, Fin m → ℕ) (n : ℕ) : Set ℕ :=
    if hn : n < p.1 then {p.2 ⟨n, hn⟩} else Set.Iic (l n)
  let K (p : Σ m : ℕ, Fin m → ℕ) := {v : ℕ → ℕ | ∀ n, v n ∈ digits p n}
  have hK (p) : IsCompact (K p) := by
    refine isCompact_pi_infinite (s := digits p) fun n => ?_
    unfold digits
    split
    · exact isCompact_singleton
    · exact (Set.finite_Iic_nat _).isCompact
  have hunion : {v : ℕ → ℕ | ∀ᶠ n in atTop, v n ≤ l n} = ⋃ p, K p := by
    ext v
    constructor
    · intro hv
      obtain ⟨m, hm⟩ := eventually_atTop.mp hv
      refine Set.mem_iUnion.mpr ⟨⟨m, fun i => v i.val⟩, fun n => ?_⟩
      unfold digits
      split
      · exact Set.mem_singleton_iff.mpr rfl
      · next hn => exact hm n (le_of_not_gt hn)
    · intro hv
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hv
      refine eventually_atTop.mpr ⟨p.1, fun n hn => ?_⟩
      simpa only [digits, dite_eq_right (not_lt.mpr hn), Set.mem_Iic] using hp n
  rw [hunion]
  exact isSigmaCompact_iUnion_of_isCompact K hK

/-- Section 6. At coordinate `n + 1` of the paper, take a multiple of
`2 ^ (n + 1)` above the entire corresponding projection of compact set `n`. -/
theorem multiples_escape (K : ℕ → Set (ℕ → ℕ)) (hK : ∀ n, IsCompact (K n)) :
    ∃ v : ℕ → ℕ, (∀ n, 2 ^ (n + 1) ∣ v n) ∧ v ∉ ⋃ n, K n := by
  have hb (n : ℕ) : BddAbove ((fun v : ℕ → ℕ => v n) '' K n) :=
    ((hK n).image (continuous_apply n)).finite_of_discrete.bddAbove
  choose b hb using hb
  let v (n : ℕ) := 2 ^ (n + 1) * (b n + 1)
  refine ⟨v, fun n => Nat.dvd_mul_right _ _, ?_⟩
  intro hv
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
  have hle : v n ≤ b n := hb n (Set.mem_image_of_mem (fun w : ℕ → ℕ => w n) hn)
  have hlt : b n < v n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  exact (not_lt_of_ge hle) hlt

/-- The sparse digit condition in Section 6 cannot fit inside any σ-compact set. -/
theorem multiples_escape_sigmaCompact {S : Set (ℕ → ℕ)} (hS : IsSigmaCompact S) :
    ∃ v : ℕ → ℕ, (∀ n, 2 ^ (n + 1) ∣ v n) ∧ v ∉ S := by
  obtain ⟨K, hK, rfl⟩ := hS
  exact multiples_escape K hK

end OccasionalBounds
