import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.GroupAction.Quotient

/-! §5.2. Infinite orbits let one translate move a whole finite set off
another. Each forbidden pair of coordinates excludes at most one left
coset of a point stabilizer. -/

open scoped Pointwise
namespace Paper8

/-- §5.2. The finite-set displacement used to choose the common multiplier
for all lifts, by B. H. Neumann's coset covering lemma. -/
theorem move_off {Q I : Type} [Group Q] [MulAction Q I]
    (ho : ∀ i : I, (MulAction.orbit Q i).Infinite) (T S : Finset I) :
    ∃ r : Q, ∀ i ∈ T, r • i ∉ S := by
  classical
  by_contra! hit
  have reps (a : I × I) : ∃ g : Q, ∀ r : Q, r • a.1 = a.2 → g • a.1 = a.2 := by
    by_cases h : ∃ g : Q, g • a.1 = a.2
    · exact ⟨h.choose, fun _ _ => h.choose_spec⟩
    · exact ⟨1, fun r hr => (h ⟨r, hr⟩).elim⟩
  choose g hg using reps
  let H (a : I × I) := MulAction.stabilizer Q a.1
  have cover : ⋃ a ∈ T ×ˢ S, g a • (H a : Set Q) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro r
    obtain ⟨i, hi, hr⟩ := hit r
    refine Set.mem_iUnion₂.mpr ⟨(i, r • i), Finset.mem_product.mpr ⟨hi, hr⟩, ?_⟩
    rw [mem_leftCoset_iff]
    change _ ∈ MulAction.stabilizer Q i
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact (hg (i, r • i) r rfl).symm
  obtain ⟨a, _, ha⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
  let : (MulAction.stabilizer Q a.1).FiniteIndex := ha
  exact ho a.1 (Set.finite_coe_iff.mp
    (Finite.of_injective _ (MulAction.orbitEquivQuotientStabilizer Q a.1).injective))

end Paper8
