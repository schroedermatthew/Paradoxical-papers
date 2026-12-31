import ExceptionalSets.LampGroup
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # §1. The free Borel action and its generators -/

noncomputable section
open Set Filter Topology LaurentPolynomial
open scoped Classical
namespace ExceptionalSets.Lamp
variable {p : ℕ} [hp : Fact p.Prime] {a : ℤ_[p]ˣ}
local instance : MeasurableSpace ℤ_[p] := borel _
local instance : BorelSpace ℤ_[p] := ⟨rfl⟩

def act (a : ℤ_[p]ˣ) (w : W) (x : ℤ_[p]) := value a w.f + (a^w.h).val*x

theorem act_mul (a : ℤ_[p]ˣ) (w v : W) (x : ℤ_[p]) :
    act a (w*v) x = act a w (act a v x) := by
  change value a (w.f + T w.h*v.f) + (a^(w.h+v.h)).val*x = _
  rw [map_add,map_mul,show value a (T w.h) = _ from eval₂_T _ _ _,zpow_add,Units.val_mul]
  unfold act
  ring

theorem act_one (a : ℤ_[p]ˣ) (x : ℤ_[p]) : act a 1 x = x := by
  change value a 0 + (a^(0:ℤ)).val*x = _
  rw [map_zero,zpow_zero,Units.val_one,one_mul,zero_add]

theorem act_gen (a : ℤ_[p]ˣ) (b : Bool) (x : ℤ_[p]) :
    act a (gen b) x = generators a b x := by
  cases b
  · change value a 0 + (a^(1:ℤ)).val*x = _
    rw [map_zero,zero_add,zpow_one,(generators_apply _ _).1]
  · change value a (T 1) + (a^(1:ℤ)).val*x = _
    rw [value,eval₂_T,zpow_one,(generators_apply _ _).2,mul_add,mul_one,add_comm]

theorem translation (a : ℤ_[p]ˣ) (x : ℤ_[p]) :
    (generators a false).symm (generators a true x) = x+1 := by
  apply (generators a false).injective
  rw [Homeomorph.apply_symm_apply,(generators_apply _ _).2,(generators_apply _ _).1]

def domain (a : ℤ_[p]ˣ) : Set ℤ_[p] := (excluded a)ᶜ

theorem standard (a : ℤ_[p]ˣ) : StandardBorelSpace (domain a) :=
  (excluded_countable a).measurableSet.compl.standardBorel

theorem invariant (w : W) {x : ℤ_[p]} (hx : x ∈ domain a) : act a w x ∈ domain a := by
  intro h
  have inv : ((act a w⁻¹ (act a w x)) : ℚ_[p]) ∈ generated a :=
    (generated a).add_mem (value_mem a _) ((generated a).mul_mem (power_mem a _) h)
  rw [← act_mul,inv_mul_cancel,act_one] at inv
  exact hx inv

def action (a : ℤ_[p]ˣ) : W →* Equiv.Perm (domain a) where
  toFun w :=
    { toFun := fun x => ⟨act a w x,invariant w x.prop⟩
      invFun := fun x => ⟨act a w⁻¹ x,invariant w⁻¹ x.prop⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change act a w⁻¹ (act a w x) = _
        rw [← act_mul,inv_mul_cancel,act_one]
      right_inv := by
        intro x
        apply Subtype.ext
        change act a w (act a w⁻¹ x) = _
        rw [← act_mul,mul_inv_cancel,act_one] }
  map_one' := Equiv.ext fun x => Subtype.ext (act_one a x)
  map_mul' w v := Equiv.ext fun x => Subtype.ext (act_mul a w v x)

theorem measurable (a : ℤ_[p]ˣ) (w : W) : Measurable (action a w) := by
  have h : Continuous (act a w) := continuous_const.add (continuous_const.mul continuous_id)
  exact (h.measurable.comp measurable_subtypeVal).subtype_mk

theorem free (tr : Transcendental ℚ (a.val : ℚ_[p])) (w : W) (x : domain a)
    (h : action a w x = x) : w = 1 := by
  have e := fixed (n := w.h) (f := w.f) tr x.prop (congrArg Subtype.val h)
  exact W.ext e.1 e.2

theorem order_infinite (tr : Transcendental ℚ (a.val : ℚ_[p])) :
    ∀ n : ℕ, 0 < n → a^n ≠ 1 := by
  intro n hn eq
  have h : (n:ℤ) = 0 := order tr (by rw [zpow_natCast,eq])
  omega

#print axioms free
#print axioms standard
#print axioms measurable
end ExceptionalSets.Lamp
