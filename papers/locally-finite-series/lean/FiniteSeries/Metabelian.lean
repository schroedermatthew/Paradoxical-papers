import FiniteSeries.Projection

/-! # §6.1. The reflection subgroup is metabelian -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)

def atSite (d : ℕ) (i : ℤ) : Kernel χ →* Row d where
  toFun x := (config χ x).1 d i
  map_one' := by simp
  map_mul' _ _ := by simp

theorem rotation {p} (a b : DihedralGroup p) : ∃ z, ⁅a,b⁆ = r z := by
  cases a <;> cases b <;> simp [commutatorElement_def]
  exact ⟨0,rfl⟩

theorem twice {p} (a b c d : DihedralGroup p) : ⁅⁅a,b⁆,⁅c,d⁆⁆ = 1 := by
  obtain ⟨i,e⟩ := rotation a b
  obtain ⟨j,f⟩ := rotation c d
  rw [commutatorElement_eq_one_iff_mul_comm,e,f,r_mul_r,r_mul_r,add_comm]

theorem metabelian : ⁅⁅reflections χ,reflections χ⁆,⁅reflections χ,reflections χ⁆⁆ ≤ ⊥ := by
  apply eq_bot_iff.mp
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer,Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_centralizer_iff_commutator_eq_one']
  suffices ⁅reflections χ,reflections χ⁆ ≤ Subgroup.centralizer {⁅a,b⁆} by
    intro x hx
    have q := Subgroup.mem_centralizer_iff.mp (this hx) _ (Set.mem_singleton _)
    exact commutatorElement_eq_one_iff_mul_comm.mpr q
  rw [Subgroup.commutator_le]
  intro c hc d hd
  apply Subgroup.mem_centralizer_iff_commutator_eq_one.mpr
  rintro _ rfl
  let F (x) (h : x ∈ reflections χ) : Kernel χ := ⟨x,le_kernel χ h⟩
  let x := ⁅⁅F a ha,F b hb⁆,⁅F c hc,F d hd⁆⁆
  have l : x.val ∈ reflections χ := by
    change ⁅⁅a,b⁆,⁅c,d⁆⁆ ∈ _
    have u := Subgroup.commutator_le_left (reflections χ) (reflections χ)
    exact u (Subgroup.commutator_mem_commutator (u (Subgroup.commutator_mem_commutator ha hb))
      (u (Subgroup.commutator_mem_commutator hc hd)))
  obtain ⟨p,q⟩ := (refl_iff χ _).mp l
  change x.val = 1
  apply Subtype.ext
  apply SemidirectProduct.ext _ p
  apply Prod.ext _ q
  funext j i
  change atSite χ j i x = 1
  unfold x
  rw [map_commutatorElement,map_commutatorElement,map_commutatorElement,twice]

end FiniteSeries.Model
