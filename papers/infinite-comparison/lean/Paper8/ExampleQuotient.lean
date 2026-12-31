import Paper8.ExampleActions
import Paper8.ExampleNormal

/-! §10.2. Comparing multiplicities for two quotient maps. If the first
kernel has finite image under the second map, that image bounds the
loss in converting one repetition estimate to the other. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8

theorem repetitions_change {G Q R : Type} [Group G] [Group Q] [Group R]
    (π : G →* Q) (ρ : G →* R) (hs : Function.Surjective π)
    [Finite (π.ker.map ρ)] (F : Finset G) :
    repetitions π F ≤ repetitions ρ F * Nat.card (π.ker.map ρ) := by
  rw [repetitions_le_iff]
  intro q
  obtain ⟨a,ha⟩ := hs q
  let S := F.filter fun g => π g = q
  have bound : S.card ≤ repetitions ρ F * (S.image ρ).card := by
    apply card_le_mul_card_image
    intro r _
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      ((repetitions_le_iff ρ F _).mp le_rfl r)
  let f (r : S.image ρ) : π.ker.map ρ := ⟨(ρ a)⁻¹ * r.val,by
    obtain ⟨g,hg,he⟩ := mem_image.mp r.property
    exact ⟨a⁻¹ * g,by simp [MonoidHom.mem_ker,ha,(mem_filter.mp hg).2],
      by rw [map_mul,map_inv,he]⟩⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  exact bound.trans (Nat.mul_le_mul_left _ (by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f inj))

namespace Plane
open Rotate

theorem finite_lamp_image {R : Type} [Group R] (ρ : Regular →* R)
    (hs : Function.Surjective ρ) {p : ℕ} (ht : Towers R p) :
    Finite (πReg.ker.map ρ) := by
  let : (πReg.ker.map ρ).Normal := Subgroup.Normal.map inferInstance ρ hs
  let : Group.IsSolvable πReg.ker := by
    change Group.IsSolvable ((Wreath.projection Z Q Q).ker)
    rw [Wreath.kernel]
    exact Group.isSolvable_of_surjective (SemidirectProduct.inl : lamps Z Q →* Regular).rangeRestrict_surjective
  let : Group.IsSolvable (πReg.ker.map ρ) := Group.isSolvable_of_surjective
    (ρ.subgroupMap_surjective πReg.ker)
  exact finite_solvable_normal _ ht

/-- The obstruction persists for every quotient onto a group with towers.
The new target can still be a single open arc at the identity. -/
theorem every_quotient {R : Type} [Group R] (ρ : Regular →* R)
    (hs : Function.Surjective ρ) {p : ℕ} (ht : Towers R p)
    (t : ℝ) (hit : Irrational t) (r : ℕ) :
    let _ := action Ends.Space Q (t : Rotate.Circle) (MonoidHom.id Q)
    ∃ O : Set (K Q), IsOpen O ∧ O.Nonempty ∧ r < mπ ρ O := by
  let _ := action Ends.Space Q (t : Rotate.Circle) (MonoidHom.id Q)
  obtain ⟨⟨hc,hm,_⟩,formula⟩ := regular_example t hit
  let : Finite (πReg.ker.map ρ) := finite_lamp_image ρ hs ht
  let b := Nat.card (πReg.ker.map ρ)
  let ℓ := 1 / ((r*b : ℕ) + 1 : ℝ)
  have hl : 0 < ℓ := by unfold ℓ; positivity
  let O := {y : K Q | y.2 1 ∈ Metric.ball 0 (ℓ/2)}
  have ho : IsOpen O := Metric.isOpen_ball.preimage ((continuous_apply 1).comp continuous_snd)
  have hn : O.Nonempty := ⟨(Classical.arbitrary Ends.Space,fun _ => 0),by
    change (0 : Rotate.Circle) ∈ Metric.ball 0 (ℓ/2)
    exact Metric.mem_ball_self (by positivity)⟩
  refine ⟨O,ho,hn,?_⟩
  obtain ⟨F,hF,he⟩ := mπ_attained ρ ((minimal_iff_hits _ _).mp hm) ho hn
  have le := (mπ_le πReg hF).trans (repetitions_change πReg ρ (Wreath.onto Z Q Q) F)
  have eq : r*b + 1 ≤ mπ πReg O := by
    rw [show mπ πReg O = _ from formula 0 ℓ hl]
    exact Nat.succ_le_succ (Nat.le_floor (by simp [ℓ]))
  rw [he] at le
  exact lt_of_not_ge fun hr => Nat.not_succ_le_self (r*b) (eq.trans (le.trans (Nat.mul_le_mul_right b hr)))

end Plane
end Paper8
