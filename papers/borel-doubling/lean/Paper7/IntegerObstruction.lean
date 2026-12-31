import Paper7.AutoRayExamples
import Paper7.ThresholdValue
import Mathlib.Data.Int.Interval

/-! # §4.2. Compression need not double even one amplification

On the integer line use the same bound on displacements on every
tag. There are too few places in the enlarged interval.
-/

open Function Set Multiplicative
namespace Paper7.Auto.Line

theorem obstruction (m : ℕ) (hm : 1 ≤ m) : ¬ Packs Z Z (2*m) m := by
  rintro ⟨l,h,_,hi⟩
  obtain ⟨b,hb⟩ := (h.image (fun p => p.1.toAdd.natAbs)).bddAbove
  let I := Finset.Icc (0 : ℤ) (2*b)
  let J := Finset.Icc (-(b : ℤ)) (3*b)
  let f (a : ℤ × Fin (2*m)) :=
    ((dispatch l (ofAdd a.1,a.2)).1.toAdd,(dispatch l (ofAdd a.1,a.2)).2)
  have inj : Injective f := by
    intro x y e
    have a := hi (Prod.ext (toAdd.injective (congrArg Prod.fst e)) (congrArg Prod.snd e) :
      dispatch l (ofAdd x.1,x.2) = dispatch l (ofAdd y.1,y.2))
    exact Prod.ext (ofAdd.injective (congrArg Prod.fst a)) (congrArg Prod.snd a)
  have sub : (I ×ˢ Finset.univ).image f ⊆ J ×ˢ Finset.univ := by
    intro y hy
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,Finset.mem_univ _⟩
    have a := Finset.mem_Icc.mp (Finset.mem_product.mp hx).1
    have t : (l (ofAdd x,i)).1.toAdd.natAbs ≤ b :=
      hb (mem_image_of_mem _ (mem_range_self _))
    change -(b : ℤ) ≤ (l (ofAdd x,i)).1.toAdd + x ∧ (l (ofAdd x,i)).1.toAdd + x ≤ 3*b
    omega
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_product,Finset.card_product,
    Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,← mul_assoc] at card
  have e : J.card < I.card * 2 := by
    simp only [J,I,Int.card_Icc]
    omega
  exact (not_lt_of_ge card) (Nat.mul_lt_mul_of_pos_right e hm)

theorem compression_only : FiniteCompression Z Z ∧ Copies.threshold Z Z = ⊤ :=
  ⟨compression,Copies.threshold_top.mpr obstruction⟩

end Paper7.Auto.Line
