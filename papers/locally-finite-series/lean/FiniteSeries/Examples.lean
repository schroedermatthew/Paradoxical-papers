import FiniteSeries.Realization
import FiniteSeries.Metabelian

/-! # §6. The two mixed examples -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)

open Paint

def site (n : ℕ) : reflections χ →* DihedralGroup (prime (2*n)) :=
  (atSite χ (2*n) n).comp (Subgroup.inclusion (le_kernel χ))

def sites (q : Q) (u : (χ q).toAdd = 1) : Rows.Sites (up χ q) (a χ) (b χ) where
  p n := prime (2*n)
  large n _ := by simpa [mul_pow] using high (2*n)
  e := site χ
  left n h z := by
    have r := run χ q u z (A 0)
    rw [shift_A,zero_add] at r
    change (((inr q : World χ)^z * inl (A 0) * ((inr q)^z)⁻¹).left).1 (2*n) n = _
    rw [r,left_inl]
    simp [A,h,eq_comm]
  right n h z := by
    have r := run χ q u z (B 0)
    rw [shift_B,zero_add] at r
    change (((inr q : World χ)^z * inl (B 0) * ((inr q)^z)⁻¹).left).1 (2*n) n = _
    rw [r,left_inl]
    simp only [B,show 0 < 2*n by omega,true_and,show (n:ℤ) = z+↑(2*n) ↔ z = -↑n by omega]

def conclusions (X : Type) [MulAction (group χ) X] [MeasurableSpace X] :=
    Hyperfinite (group χ) X ∧
    (∀ H : Subgroup (group χ), H.FiniteIndex → ¬ Group.IsSolvable H) ∧
    (¬ Slow ⊥ (Kernel χ))

theorem mixed [Group.FG Q] [Group.IsNilpotent Q] (q : Q) (u : (χ q).toAdd = 1)
    (X : Type) [MulAction (group χ) X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul (group χ) X] : conclusions χ X :=
  Mixed.proposition5_of_layers (locally_finite χ) (le_kernel χ) (metabelian χ)
    (fc χ) (up χ q) _ _ (sites χ q u) _ (lamp_inj χ) (disjoint_lamps χ q u)

def cyclic := MonoidHom.id (Multiplicative ℤ)
def horizontal : Heisenberg →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd p.x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cyclic_case (X : Type) [MulAction (group cyclic) X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul (group cyclic) X] :
    Group.FG (group cyclic) ∧ conclusions cyclic X :=
  ⟨inferInstance,mixed cyclic (Multiplicative.ofAdd 1) rfl X⟩

theorem heisenberg_case (X : Type) [MulAction (group horizontal) X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul (group horizontal) X] :
    Group.FG (group horizontal) ∧ conclusions horizontal X ∧
      ∀ (P : Type) [Group P] (π : group horizontal →* P), LocallyFinite π →
        ∀ H : Subgroup P, H.FiniteIndex → ¬ (∀ a ∈ H, ∀ b ∈ H, a*b = b*a) :=
  ⟨inferInstance,mixed horizontal Heisenberg.u rfl X,fun _ _ π h H _ =>
    Heisenberg.obstruction (proj horizontal) (surj horizontal) π h H⟩

#print axioms cyclic_case
#print axioms heisenberg_case

end FiniteSeries.Model
