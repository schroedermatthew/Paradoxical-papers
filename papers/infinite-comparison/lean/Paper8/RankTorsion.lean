import Paper8.RankBound
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! §7.4. In an abelian group of Prüfer rank ≤ r, every finite
list killed by m has at most m^r distinct entries. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.AddBound
variable {X : Type} [AddCommGroup X] {r m : ℕ}

private theorem reduce (hm : 0 < m) (x : X) (hx : m • x = 0) (n : ℤ) :
    ∃ k : Fin m, n • x = k.val • x := by
  have h₁ := Int.emod_nonneg n (show (m : ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos n (show (0:ℤ) < m by omega)
  let k : Fin m := ⟨(n % m).toNat, by omega⟩
  have he : (k.val : ℤ) = n % m := Int.toNat_of_nonneg h₁
  refine ⟨k,?_⟩
  calc
    n • x = (n % m + m * (n / m)) • x := by rw [Int.emod_add_mul_ediv]
    _ = k.val • x := by
      rw [add_smul,mul_comm (m:ℤ),mul_smul,← he,natCast_zsmul,natCast_zsmul,
        hx,smul_zero,add_zero]

theorem killed_card (h : AddBound X r) (hm : 0 < m)
    (F : Finset X) (hf : ∀ x ∈ F, m • x = 0) : F.card ≤ m ^ r := by
  obtain ⟨T,ht,eq⟩ := h F
  have sub : AddSubgroup.closure (T : Set X) ≤ (nsmulAddMonoidHom (α := X) m).ker := by
    rw [eq]
    exact (AddSubgroup.closure_le _).mpr (fun x hx => hf x hx)
  let f (a : T → Fin m) := ∑ i : T, (a i).val • i.val
  have cover : F ⊆ univ.image f := by
    intro x hx
    have h' : x ∈ AddSubgroup.closure (T : Set X) := by
      rw [eq]
      exact AddSubgroup.subset_closure hx
    obtain ⟨a,ea⟩ := AddSubgroup.mem_closure_iff_of_fintype.mp h'
    choose k hk using fun i : T =>
      reduce hm i.val (sub (AddSubgroup.subset_closure i.property)) (a i)
    exact mem_image.mpr ⟨k,mem_univ _,(sum_congr rfl (fun i _ => (hk i).symm)).trans ea.symm⟩
  apply (card_le_card cover).trans (card_image_le.trans ?_)
  simpa [Fintype.card_fun] using Nat.pow_le_pow_right hm ht

theorem killed_finite (h : AddBound X r) (hm : 0 < m) : {x : X | m • x = 0}.Finite := by
  by_contra hn
  obtain ⟨F,hf,card⟩ := Set.Infinite.exists_subset_card_eq hn (m^r + 1)
  have bound := killed_card h hm F (fun x hx => hf hx)
  exact Nat.not_succ_le_self _ (card ▸ bound)

end Paper8.AddBound
