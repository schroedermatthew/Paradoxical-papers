import LampDimension.Horizontal
import LampDimension.Incidence
import LampDimension.Insertion

/-! §4. Count the blocks meeting the support of a local test. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}
open Horizontal

theorem edits_box {f : Bag m} (v : ∑ i, f i = r) : edits f ∈ box m r := by
  refine mem_box_iff.mpr ⟨rfl,zero_coeff _,fun j => ?_⟩
  by_cases e : j < -(m:ℤ) ∨ (m:ℤ) < j
  · rw [zero_coeff _ j e]; simp
  let i := pick m j
  have lt (b) : f (some (i,b)) ≤ r := by
    rw [← v]
    exact single_le_sum (f := fun j => f j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have eq : j = address i := (pick_eq (by omega) (by omega)).symm
  rw [eq,coeff,diff,abs_le]
  have := lt true
  have := lt false
  omega

variable {X : Type} [MulAction W X]

theorem block_count {B : X → Finset X}
    (meet : ∀ x, ((fun g : W => B (g • x)) '' (box m r : Set W)).encard ≤ ↑(2:ℕ))
    (x : X) : ((supp (desc m m r) x).image B).card ≤ (2*m+1)*2 := by
  let S (j : ℤ) := (box m r).image (fun g : W => B (g • (T j • x)))
  have le (j) : (S j).card ≤ 2 := by
    have t := meet (T j • x)
    rw [← coe_image,Set.encard_coe_eq_coe_finsetCard] at t
    exact_mod_cast t
  let I := Icc (-(m:ℤ)) m
  have size : I.card = 2*m+1 := by unfold I; rw [Int.card_Icc]; omega
  have sub : (supp (desc m m r) x).image B ⊆ I.biUnion S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨j,f⟩,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨d,t⟩ := mem_desc.mp hj
    refine mem_biUnion.mpr ⟨j,mem_Icc.mpr d,mem_image.mpr ⟨edits f,edits_box t,?_⟩⟩
    simp [land,act,mul_smul]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  apply le_trans (sum_le_sum (s := I) (fun j _ => le j))
  simp [size]

end LampDimension.Routes
