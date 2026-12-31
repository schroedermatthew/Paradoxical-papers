import Paper9.CutFolner
import Paper9.EmbedPoly
import Mathlib.Data.Int.Interval

/-! Left Følner sets for finite and cyclic groups. -/
open Finset
open scoped Pointwise Classical
noncomputable section
namespace Paper9.Amenable
variable {G : Type} [Group G]

theorem of_finite [Finite G] : Amenable G := by
  let := Fintype.ofFinite G
  intro T _ ε pos
  refine ⟨univ,univ_nonempty,lt_of_le_of_lt (Nat.cast_le.mpr
    (card_le_card (subset_univ _))) ?_⟩
  exact lt_mul_of_one_lt_left (by positivity) (by linarith)

theorem cyclic [IsCyclic G] : Amenable G := by
  obtain ⟨g,h⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have all (t : G) : ∃ m : ℤ, g ^ m = t :=
    Subgroup.mem_zpowers_iff.mp (show t ∈ Subgroup.zpowers g from h.symm ▸ Subgroup.mem_top _)
  choose k hk using all
  by_cases a : IsOfFinOrder g
  · have := a.finite_zpowers
    have : Finite G := Finite.of_surjective (Subtype.val : Subgroup.zpowers g → G)
      (fun t => ⟨⟨t,h.symm ▸ Subgroup.mem_top _⟩,rfl⟩)
    exact of_finite
  intro T _ ε pos
  obtain ⟨b,hb⟩ := (T.image fun t => (k t).natAbs).exists_le
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (b : ℝ) / ε)
  let B (m : ℕ) := (Icc (-(m : ℤ)) (m : ℤ)).image (fun i => g ^ i)
  have size (m) : (B m).card = 2*m+1 := by
    rw [show B m = _ from rfl,Finset.card_image_of_injective _
      (injective_zpow_iff_not_isOfFinOrder.mpr a),Int.card_Icc]
    omega
  refine ⟨B n,card_pos.mp (by rw [size]; omega),?_⟩
  have sub : T * B n ⊆ B (n+b) := by
    intro u hu
    obtain ⟨t,ht,y,hy,rfl⟩ := mem_mul.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have z : (k t).natAbs ≤ b := hb _ (mem_image_of_mem _ ht)
    exact mem_image.mpr ⟨k t+i,mem_Icc.mpr (by omega),by rw [zpow_add,hk]⟩
  apply lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub))
  rw [size,size]
  push_cast
  nlinarith [(div_lt_iff₀ pos).mp hn]

end Paper9.Amenable
