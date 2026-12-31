import Paper7.OppositeCountMaximal
import Paper7.OppositeCountDeep

/-!
# Paper 7, §15.2. A common label for the two counting conclusions

At any fixed level the number of bad predecessor blocks depends only
on the top rooted type. Earlier translations preserve that type. This
is precisely the nested invariance needed by the maximal inequality.
-/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open scoped ENNReal Paper7.TreeGame.Fine
namespace Paper7.TreeGame
variable {n : ℕ}

namespace Meetings
open Averaging
variable [NeZero n] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
  (M : Meetings μ p g t) (P : Propagation p g t d)

theorem hits_eq (k R h : ℕ) (z y : Ω)
    (same : M.vertex (k+R+h) z = M.vertex (k+R+h) y) :
    hits (M.translate (k+R) h) (M.bad k R) z = hits (M.translate (k+R) h) (M.bad k R) y := by
  let S := fun z => Finset.univ.filter fun i => M.translate (k+R) h i z ∈ M.bad k R
  have e (z x) : x ∈ (S z).image (M.ancestor (k+R) h z) ↔
      InputsBelow h (M.vertex (k+R+h) z) x ∧ ¬ Full p t R x := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨M.below_ancestor _ _ _ _,(Finset.mem_filter.mp hi).2⟩
    · rintro ⟨hb,hf⟩
      obtain ⟨i,rfl⟩ := (M.below_iff_translate _ _ _ _).mp hb
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩
  have eq : (S z).image (M.ancestor (k+R) h z) = (S y).image (M.ancestor (k+R) h y) := by
    ext x
    rw [e,e,same]
  have card := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (M.ancestor_inj _ _ _),
    Finset.card_image_of_injective _ (M.ancestor_inj _ _ _)] at card
  exact card

include P
variable [IsProbabilityMeasure μ]

theorem common_label (R : ℕ) :
    ∃ (k : ℕ) (z : Ω), (∀ h b : ℕ, ∃ j ≥ b, Full p t h (M.vertex (j+h) z)) ∧
      ∀ h : ℕ, ∃ U : Finset (Fin (n^h)), n^h ≤ 2 * U.card ∧
        ∀ i ∈ U, Full p t R (M.ancestor (k+R) h z i) := by
  have zero := ENNReal.Tendsto.const_mul (a := 2) (M.bad_limit P R) (Or.inr (by simp))
  rw [mul_zero] at zero
  obtain ⟨k,hk⟩ := (zero.eventually_lt_const zero_lt_one).exists
  let u := M.translate (k+R)
  let A := ⋃ j, high u (M.bad k R) j
  have bound : μ A ≤ 2 * μ (M.bad k R) := by
    refine maximal (m := fun j => n^j) u (fun _ => pow_pos (NeZero.pos _) _)
      (M.translate_preserves (k+R)) (M.bad_measurable P k R) ?_
    intro i j hij a z
    exact M.hits_eq k R j _ _ (M.same_later _ _ (Nat.add_le_add_left hij _) (M.move_top _ _ z a))
  let L := {z | ∀ h b : ℕ, ∃ j ≥ b, Full p t h (M.vertex (j+h) z)}
  have late : μ Lᶜ = 0 := ae_iff.mp (M.arbitrarily_late P)
  have witness : ∃ z ∈ L, z ∉ A := by
    by_contra! fail
    have sub : (univ : Set Ω) ⊆ A ∪ Lᶜ := fun z _ =>
      (Classical.em (z ∈ L)).imp_left (fail z)
    have e := (measure_mono (μ := μ) sub).trans (measure_union_le _ _)
    rw [late,add_zero,measure_univ] at e
    exact (e.trans bound).not_gt hk
  obtain ⟨z,hz,ha⟩ := witness
  refine ⟨k,z,hz,fun h => ?_⟩
  let test := fun i => u h i z ∈ M.bad k R
  have le : 2 * (Finset.univ.filter test).card ≤ n^h :=
    le_of_not_gt fun e => ha (mem_iUnion.mpr ⟨h,e⟩)
  refine ⟨Finset.univ.filter (fun i => ¬ test i),?_,fun i hi =>
    not_not.mp (Finset.mem_filter.mp hi).2⟩
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ) test
  rw [Finset.card_univ,Fintype.card_fin] at e
  omega

end Meetings
end Paper7.TreeGame
