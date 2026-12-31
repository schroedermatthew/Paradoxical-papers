import FiniteSeries.WreathCount
import FiniteSeries.Membership

/-! # §5.1. The shift and lamp alphabet generates precisely the restricted wreath product -/

noncomputable section
namespace FiniteSeries.Wreath
open Set SemidirectProduct Model Lamps Paint
open scoped Classical Pointwise

theorem shift_mem (j : Multiplicative ℤ) : inr j ∈ wreath := by
  have h : t ∈ wreath := Subgroup.subset_closure (Finset.mem_insert_self ..)
  have a := wreath.zpow_mem h j.toAdd
  unfold t at a
  rw [← map_zpow] at a
  have e : Multiplicative.ofAdd (1:ℤ) ^ j.toAdd = j := by
    apply Multiplicative.toAdd.injective
    simp
  rwa [e] at a

theorem all_lights (i : ℤ) (g : Lamp) : inl (light i g) ∈ wreath := by
  have b : bulb g ∈ wreath := Subgroup.subset_closure (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ g))))
  have h := wreath.zpow_mem (shift_mem (Multiplicative.ofAdd 1)) i
  have p := run cyclic (Multiplicative.ofAdd 1) rfl i (light 0 g)
  rw [shift_light,zero_add] at p
  rw [← p]
  exact wreath.mul_mem (wreath.mul_mem h b) (wreath.inv_mem h)

theorem membership (x : W) :
    x ∈ wreath ↔ x.left.1 = 1 ∧ ∃ I : Finset ℤ, x.left.2 ∈ box I := by
  constructor
  · intro h
    obtain ⟨n,f⟩ := generates ⟨x,h⟩
    obtain ⟨_,a,b⟩ := travel _ _ (words n _ f)
    exact ⟨a,_,b⟩
  rintro ⟨a,_,e⟩
  have m : inl x.left ∈ wreath := by
    rw [show x.left = (1,x.left.2) from Prod.ext a rfl]
    exact collect_lights cyclic all_lights e
  rw [← inl_left_mul_inr_right x]
  exact wreath.mul_mem m (shift_mem _)

#print axioms membership

end FiniteSeries.Wreath
