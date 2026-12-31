import Paper8.RankRational
import Paper8.RankTorsion
import Paper8.LayerAbelian

/-! Theorem A(d). The abelian subquotients of a group of bounded
Prüfer rank satisfy the two algebraic hypotheses for a layer. -/

open TensorProduct
open scoped Classical IsMulCommutative
namespace Paper8.PruferBound
variable {G R : Type} [Group G] [Group R] {N : Subgroup G} {r : ℕ}

theorem torsion_orbits [N.Normal] [IsMulCommutative N] (h : PruferBound N r) :
    TorsionOrbits N := by
  intro S x hx tx
  let a : Additive N := Additive.ofMul ⟨x,hx⟩
  have ta : IsOfFinAddOrder a :=
    isOfFinAddOrder_ofMul_iff.mpr (N.subtype_injective.isOfFinOrder_iff.mp tx)
  obtain ⟨m,hm,ha⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ta
  apply ((h.additive.killed_finite hm).image (Abelian.val N)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨Abelian.act N g.val a,show m • Abelian.act N g.val a = 0 by
    rw [← map_nsmul,ha,map_zero], Abelian.act_val _ _ _⟩

theorem factor (h : PruferBound N r) (B : Subgroup G) (sub : B ≤ N) (ρ : G →* R)
    [IsMulCommutative (B.map ρ)] [(B.map ρ).Normal] :
    FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive (B.map ρ)) ∧ TorsionOrbits (B.map ρ) := by
  have bound := (h.mono sub).map ρ
  exact ⟨bound.additive.finite_rank,bound.torsion_orbits⟩

end Paper8.PruferBound
