import Paper8.RankExampleMatrix

/-! §10.3. The quotient acts on the plane part of the second kernel,
fixing its integer coordinate. -/

open Paper8.Plane SemidirectProduct
noncomputable section
namespace Paper8.Dyadic

theorem scale₂_eq (k : Z) : scale₂ k = (scale₂ z)^k.toAdd := by
  rw [← map_zpow]
  congr 1
  change k.toAdd = k.toAdd • (1:ℤ)
  simp

theorem commute_matrix (q : Q) (k : Z) (x : PlaneD) :
    matrix q (scale₂ k x) = scale₂ k (matrix q x) := by
  have comm : Commute (matrix q) (scale₂ z) := by
    apply MulEquiv.ext
    intro t
    change matrix q (scale₂ z t) = scale₂ z (matrix q t)
    rw [scale₂_z,scale₂_z,map_pow]
  rw [scale₂_eq]
  exact DFunLike.congr_fun (comm.zpow_right k.toAdd).eq x

def actionAut (q : Q) : MulAut N where
  toFun x := ⟨matrix q x.left,x.right⟩
  invFun x := ⟨matrix q⁻¹ x.left,x.right⟩
  left_inv x := SemidirectProduct.ext (by change matrix q⁻¹ (matrix q x.left) = _; rw [map_inv]; exact MulEquiv.symm_apply_apply _ _) rfl
  right_inv x := SemidirectProduct.ext (by change matrix q (matrix q⁻¹ x.left) = _; rw [map_inv]; exact MulEquiv.apply_symm_apply _ _) rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change matrix q (x.left * scale₂ x.right y.left) =
      matrix q x.left * scale₂ x.right (matrix q y.left)
    rw [map_mul,commute_matrix]

def action : Q →* MulAut N :=
  MonoidHom.mk' actionAut fun q r => MulEquiv.ext fun x =>
    SemidirectProduct.ext (show matrix (q*r) x.left = matrix q (matrix r x.left) by
      rw [map_mul]; rfl) rfl

abbrev Second := SemidirectProduct N Q action

end Paper8.Dyadic
