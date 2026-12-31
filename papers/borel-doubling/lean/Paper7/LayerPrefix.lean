import Paper7.LayerGroup
import Paper7.LayerQuotient
import Mathlib.SetTheory.Cardinal.Finite

/-! # Paper 7, §§14.3–14.4. Counting prefixes and bottom labels

At an extension by one letter the new cyclic factor commutes with the old
prefix group and meets it trivially. Its exponent and the old element
are therefore recovered uniquely. The action on the free shift retains
the count, including at the empty word.
-/

noncomputable section
open Function Set
namespace Paper7.Layer
variable {n : ℕ} {G I : Type} [Group G] (j : I → Cyclic n × G →* G)

/-- The product coordinates of a single extension of the prefix group. -/
def prefixEquiv (hj : ∀ i, Injective (j i)) (w : List I) (i : I) :
    H j w × Cyclic n ≃ H j (w ++ [i]) := by
  let f := fun p : H j w × Cyclic n =>
    (⟨p.1.val * arm j w i p.2,(H_snoc j w i _).mpr ⟨_,p.1.property,_,rfl⟩⟩ :
      H j (w ++ [i]))
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    have eq : a.val * arm j w i b = c.val * arm j w i d := congrArg Subtype.val e
    have h : lower j w (j i (b,1) * (j i (d,1))⁻¹) = a.val⁻¹ * c.val := by
      rw [map_mul,map_inv,← arm_apply,← arm_apply]
      apply mul_left_cancel (a := a.val)
      rw [← mul_assoc,eq,mul_inv_cancel_right,mul_inv_cancel_left]
    have same := hj i (mul_inv_eq_one.mp (lower_separate j hj w _
      (by rw [h]; exact (H j w).mul_mem ((H j w).inv_mem a.property) c.property)))
    obtain rfl : b = d := congrArg Prod.fst same
    exact Prod.ext (Subtype.ext (mul_right_cancel eq)) rfl
  · rintro ⟨v,hv⟩
    obtain ⟨a,ha,b,rfl⟩ := (H_snoc j w i _).mp hv
    exact ⟨(⟨a,ha⟩,b),rfl⟩

variable [NeZero n]

/-- The product of the cyclic groups at all nonempty prefixes has size n^|w|. -/
theorem H_card (hj : ∀ i, Injective (j i)) (w : List I) :
    Nat.card (H j w) = n ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.length_nil,pow_zero,H_nil]
    exact Nat.card_eq_one_iff_exists.mpr ⟨1,fun y => Subtype.ext (Subgroup.mem_bot.mp y.property)⟩
  | append_singleton w i ih =>
    rw [← Nat.card_congr (prefixEquiv j hj w i),Nat.card_prod,ih,List.length_append,
      List.length_singleton,pow_succ,Nat.card_eq_fintype_card,
      Fintype.card_congr (@Multiplicative.toAdd (ZMod n)),ZMod.card]

/-- Every class has the same number of actual labels as the prefix subgroup. -/
theorem labels_card (hj : ∀ i, Injective (j i)) (w : List I) (z : free G) :
    Nat.card {y : free G // ∃ a ∈ H j w, a • z = y} = n ^ w.length := by
  let f := fun a : H j w =>
    (⟨a.val • z,a.val,a.property,rfl⟩ : {y : free G // ∃ a ∈ H j w, a • z = y})
  have b : Bijective f := by
    constructor
    · intro a c e
      have eq : a.val • z = c.val • z := congrArg Subtype.val e
      apply Subtype.ext
      apply inv_mul_eq_one.mp
      by_contra ne
      exact free_smul _ ne z (by rw [mul_smul,← eq,inv_smul_smul])
    · rintro ⟨_,a,h,rfl⟩
      exact ⟨⟨a,h⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f b),H_card j hj]

/-- In the group of §14.3 the representative fiber is exactly the set of
bottom labels in this class. -/
theorem rep_card (w : List (Fin (n+1))) (z : free (TreeGroup n)) :
    Nat.card {y : free (TreeGroup n) // rep branchMap w z = rep branchMap w y} =
      n ^ w.length := by
  simp only [rep_eq_iff]
  exact labels_card branchMap branchMap_injective w z

end Paper7.Layer
