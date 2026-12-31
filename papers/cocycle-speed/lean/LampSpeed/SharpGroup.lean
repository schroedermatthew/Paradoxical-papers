import LampSpeed.Phase
import LampSpeed.Transport

/-! §5. The free Laurent semidirect product and the flattened group
are isomorphic by a map preserving height and the distinguished shift. -/

open LaurentPolynomial LampSpeed.Strip
noncomputable section
namespace LampSpeed.Phase

/-- Re-index the coefficients before flattening. -/
def coordinates (k : ℕ) : (Fin k → R) ≃+ (ℤ × Fin k →₀ ℤ) :=
  (AddEquiv.piCongrRight (fun _ : Fin k =>
    (AddMonoidAlgebra.coeffAddEquiv : R ≃+ ArrayZ))).trans
    (Finsupp.addEquivFunOnFinite.symm.trans
      (Finsupp.curryAddEquiv.symm.trans (Finsupp.domCongr (Equiv.prodComm _ _))))

theorem coordinates_apply {k : ℕ} (z : Fin k → R) (h : ℤ) (i : Fin k) :
    coordinates k z (h,i) = (z i).coeff h := by
  simp only [coordinates, AddEquiv.trans_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rfl

variable (k : ℕ) [NeZero k]

def flattenLamp : (Fin k → R) ≃+ ArrayZ :=
  (coordinates k).trans (Finsupp.domCongr (flatten k))

theorem flattenLamp_shift (h : ℤ) (z : Fin k → R) :
    flattenLamp k ((T h : R) • z) = translate (k*h) (flattenLamp k z) := by
  simp only [flattenLamp, AddEquiv.trans_apply, ← flatten_shift]
  apply congrArg (Finsupp.domCongr (flatten k))
  ext ⟨n,i⟩
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  change coordinates k ((T h : R) • z) (n,i) = coordinates k z (-h+n,i)
  rw [coordinates_apply, coordinates_apply, Pi.smul_apply, smul_eq_mul, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul]

def wreathEquiv : Wreath (Fin k → R) ≃* Lamp k where
  toFun g := ⟨flattenLamp k g.lamp, g.ht⟩
  invFun g := ⟨(flattenLamp k).symm g.lamps, g.height⟩
  left_inv g := Wreath.ext ((flattenLamp k).symm_apply_apply _) rfl
  right_inv g := Lamp.ext ((flattenLamp k).apply_symm_apply _) rfl
  map_mul' g h := by
    refine Lamp.ext ?_ rfl
    change flattenLamp k (g.lamp + (T g.ht : R) • h.lamp) =
      flattenLamp k g.lamp + translate (k*g.ht) (flattenLamp k h.lamp)
    rw [map_add, flattenLamp_shift]

@[simp] theorem wreathEquiv_height (g : Wreath (Fin k → R)) :
    (wreathEquiv k g).height = g.ht := rfl

@[simp] theorem wreathEquiv_symm_height (g : Lamp k) :
    ((wreathEquiv k).symm g).ht = g.height := rfl

@[simp] theorem wreathEquiv_tau : wreathEquiv k Wreath.tau = tau k :=
  Lamp.ext (map_zero (flattenLamp k)) rfl

end LampSpeed.Phase
