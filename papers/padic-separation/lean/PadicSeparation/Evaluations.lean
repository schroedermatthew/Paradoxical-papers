import PadicSeparation.Conjugates
import PadicSeparation.UpperValues

/-! # §2. A single list of conjugate-pair representatives for (6) and (7) -/
noncomputable section
open Polynomial Finset
namespace PadicSeparation
open TestRoots

/-- The choice of representatives is made before choosing F. The same
list is available for every nonzero difference of degree below 2h. -/
theorem evaluations {h : ℕ} (hh : 1 ≤ h) :
    ∃ z : Fin h → ℂ, ∀ F : ℤ[X], F ≠ 0 → F.natDegree < 2*h →
      (1 ≤ (∏ i, ‖(F.map (Int.castRingHom ℂ)).eval (z i)‖)^2) ∧
      ((∏ i, ‖(F.map (Int.castRingHom ℂ)).eval (z i)‖)^2 ≤ 3^F.natDegree * (M F)^(2*h)) ∧
      ∀ i, ‖(F.map (Int.castRingHom ℂ)).eval (z i)‖ ≤ 3^F.natDegree * M F := by
  obtain ⟨z,e⟩ := representatives hh
  have hm : 1 ≤ 2*h := by omega
  refine ⟨z,fun F ne d => ?_⟩
  rw [← pair_product hh e F]
  refine ⟨lower hm F ne d,upper_product hm F,?_⟩
  intro i
  have m : z i ∈ upper h := e.symm ▸ Multiset.mem_map.mpr ⟨i,mem_univ_val _,rfl⟩
  exact coordinate F (root_norm hm (Multiset.mem_filter.mp m).1)

end PadicSeparation
