import Paper8.WreathDefs
import Paper8.MoveOffHilbert
import Paper8.FiniteConjugation
import Mathlib.Data.Finset.Union

/-! §5.2. One common translation separates the supports of the two
finite families of lamps for every entry of the prescribed list. -/

noncomputable section
open scoped Classical
namespace Paper8.Wreath
open SemidirectProduct
variable {G Q I : Type} [Group G] [Group Q] [MulAction Q I]

/-- The finite union of the supports of the lamp parts. -/
def coordinates (T : Finset (Wreath G Q I)) : Finset I :=
  T.biUnion fun t => (show (Function.mulSupport t.left.val).Finite from t.left.property).toFinset

theorem mem_coordinates {T : Finset (Wreath G Q I)} {t : Wreath G Q I}
    (ht : t ∈ T) {j : I} (hj : t.left.val j ≠ 1) : j ∈ coordinates T :=
  Finset.mem_biUnion.mpr ⟨t, ht, by rw [Set.Finite.mem_toFinset]; exact hj⟩

/-- For pure lamps, disjoint supports suffice for commutation after the
shift, even when the individual coordinate groups are nonabelian. -/
theorem disjoint_conjugate (s t : Wreath G Q I) (q : Q)
    (hs : projection G Q I s = 1) (ht : projection G Q I t = 1)
    (hd : ∀ j : I, t.left.val j ≠ 1 → s.left.val (q • j) = 1) :
    (inr q⁻¹ * s * inr q) * t * (inr q⁻¹ * s * inr q)⁻¹ = t := by
  change s.right = 1 at hs
  change t.right = 1 at ht
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inr, right_inr, mul_right, hs, ht, map_one, one_mul, mul_one,
      inv_mul_cancel, MulAut.one_apply]
    apply Subtype.ext
    funext j
    change ((lampShift G Q I q⁻¹) s.left).val j * t.left.val j =
      t.left.val j * ((lampShift G Q I q⁻¹) s.left).val j
    rw [shift_apply, inv_inv]
    by_cases hj : t.left.val j = 1
    · rw [hj, one_mul, mul_one]
    · rw [hd j hj, one_mul, mul_one]
  · simp only [mul_right, ht, one_mul, mul_one]

/-- §5.2 of Theorem A(c). Take Z = T before seeing the lifts. One r
moves all the relevant supports simultaneously, and the lifts have
trivial lamp part. -/
theorem finiteConjugation (G : Type) [Group G]
    (horb : ∀ i : I, (MulAction.orbit Q i).Infinite) :
    FiniteConjugation (projection G Q I) (projection G Q I).ker := by
  intro S T hs ht
  refine ⟨T, ht, ?_⟩
  intro p h
  let a (i : Fin p) := projection G Q I (h i)
  let avoid := Finset.univ.biUnion fun i => (coordinates S).image fun j => (a i)⁻¹ • j
  obtain ⟨r, hr⟩ := move_off_hilbert horb (coordinates T) avoid
  refine ⟨r, fun i => inr (a i * r), fun i => ⟨rfl, ?_⟩⟩
  intro s hs' t ht'
  rw [← map_inv, disjoint_conjugate s t (a i * r) (hs s hs') (ht t ht')]
  · exact ht'
  intro j hj
  by_contra hn
  apply hr j (mem_coordinates ht' hj)
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  exact Finset.mem_image.mpr ⟨_, mem_coordinates hs' hn, by simp [mul_smul]⟩

end Paper8.Wreath
