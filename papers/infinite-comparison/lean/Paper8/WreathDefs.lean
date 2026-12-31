import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.SemidirectProduct

/-! §5.2. A group acts on the index set of a restricted wreath product.
The lamp group can be noncommutative. -/

namespace Paper8
variable (G Q I : Type) [Group G] [Group Q] [MulAction Q I]

/-- The lamps with finitely many coordinates different from the identity. -/
def lamps (G I : Type) [Group G] : Subgroup (I → G) where
  carrier := {f | Function.HasFiniteMulSupport f}
  one_mem' := Function.hasFiniteMulSupport_fun_one
  mul_mem' := fun hf hg => Function.HasFiniteMulSupport.mul hf hg
  inv_mem' := fun hf => Function.HasFiniteMulSupport.inv hf

private def shift (q : Q) (f : lamps G I) : lamps G I :=
  ⟨fun i => f.val (q⁻¹ • i),
    Set.Finite.preimage (MulAction.injective (q⁻¹ : Q)).injOn
      (show (Function.mulSupport f.val).Finite from f.property)⟩

/-- The left shift acts by precomposition with the inverse permutation. -/
def lampShift : Q →* MulAut (lamps G I) where
  toFun q :=
    { toFun := shift G Q I q
      invFun := shift G Q I q⁻¹
      left_inv := fun f => Subtype.ext (funext fun i =>
        show f.val (q⁻¹ • ((q⁻¹)⁻¹ • i)) = f.val i by simp)
      right_inv := fun f => Subtype.ext (funext fun i =>
        show f.val ((q⁻¹)⁻¹ • (q⁻¹ • i)) = f.val i by simp)
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    exact Subtype.ext (funext fun i =>
      show f.val ((1 : Q)⁻¹ • i) = f.val i by simp)
  map_mul' := by
    intro q r
    apply MulEquiv.ext
    intro f
    exact Subtype.ext (funext fun i =>
      show f.val ((q * r)⁻¹ • i) = f.val (r⁻¹ • q⁻¹ • i) by simp [mul_smul])

abbrev Wreath := SemidirectProduct (lamps G I) Q (lampShift G Q I)

namespace Wreath

theorem shift_apply (q : Q) (f : lamps G I) (i : I) :
    ((lampShift G Q I q) f).val i = f.val (q⁻¹ • i) := rfl

abbrev projection : Wreath G Q I →* Q := SemidirectProduct.rightHom

theorem onto : Function.Surjective (projection G Q I) :=
  SemidirectProduct.rightHom_surjective

/-- The kernel of the projection consists precisely of the lamps. -/
theorem kernel :
    (projection G Q I).ker = (SemidirectProduct.inl : lamps G I →* Wreath G Q I).range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

instance [Countable G] [Countable Q] [Countable I] : Countable (Wreath G Q I) := by
  let code (f : lamps G I) : I →₀ Additive G :=
    Finsupp.ofSupportFinite (fun i => Additive.ofMul (f.val i)) f.property
  have hc : Function.Injective code := by
    intro f g h
    exact Subtype.ext (funext fun i =>
      congrArg (fun a : I →₀ Additive G => (a i).toMul) h)
  let : Countable (Additive G) := ‹Countable G›
  let : Countable (lamps G I) := hc.countable
  exact Countable.of_equiv _ SemidirectProduct.equivProd.symm

end Wreath
end Paper8
