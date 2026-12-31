import LampSpeed.BinaryGaps
import LampSpeed.Transport
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! Section 5. The binary target, the shifted difference cocycle, and the
triviality of its pointwise kernel. No assumption about the lengths is used. -/

open Set MeasureTheory LaurentPolynomial LampSpeed.Strip
noncomputable section
namespace LampSpeed.Binary

/-- Coefficientwise reduction modulo two. -/
abbrev Bits := LaurentPolynomial (ZMod 2)

def reduce : R →+* Bits := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 2))

scoped instance : Module R Bits := Module.compHom Bits reduce

lemma reduce_smul (p : R) (f : Bits) : p • f = reduce p * f := rfl

lemma shift_coeff (h i : ℤ) (f : Bits) :
    ((T h : R) • f).coeff i = f.coeff (i-h) := by
  rw [reduce_smul,reduce,T,AddMonoidAlgebra.mapRingHom_single,map_one,
    AddMonoidAlgebra.coeff_single_mul_apply,one_mul,sub_eq_add_neg,add_comm i]

lemma reduce_onto : Function.Surjective reduce := by
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | single i r =>
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective r
    exact ⟨AddMonoidAlgebra.single i z, AddMonoidAlgebra.mapRingHom_single _ _ _⟩

def gen : Fin 1 → Bits := fun _ => 1

lemma generated : Submodule.span R (Set.range gen) = ⊤ := by
  apply top_unique
  intro f _
  obtain ⟨a,rfl⟩ := reduce_onto f
  have h : (1 : Bits) ∈ Submodule.span R (Set.range gen) :=
    Submodule.subset_span ⟨0,rfl⟩
  simpa only [reduce_smul,mul_one] using Submodule.smul_mem _ a h

lemma rank_zero : Strip.rank Bits = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  apply Module.rank_eq_zero_iff_isTorsion.mpr
  intro f
  let a : R := AddMonoidAlgebra.single 0 2
  have hn : a ≠ 0 := by
    intro he
    have := congrArg (fun p : R => p.coeff 0) he
    norm_num [a,AddMonoidAlgebra.coeff_single] at this
  refine ⟨⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,?_⟩
  change a • f = 0
  have h2 : (Int.castRingHom (ZMod 2)) (2:ℤ) = 0 := by decide
  unfold a
  rw [reduce_smul,reduce,AddMonoidAlgebra.mapRingHom_single,h2,
    AddMonoidAlgebra.single_zero,zero_mul]

namespace Exhaustion

variable {G X : Type} [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
  [MulAction G X] (E : Exhaustion G X) (χ : G → ℤ) (add : ∀ g t, χ (g*t) = χ g + χ t)

/-- The lamps belong to the direct sum even though each full array does not. -/
def code (g : G) (x : X) : Wreath Bits :=
  ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _
      ((E.blocks χ).finite_diff (x := x) (y := g • x) (h := χ g) (E.tail χ add g x))),χ g⟩

lemma coeff (g : G) (x : X) (i : ℤ) :
    (E.code χ add g x).lamp.coeff i =
      (E.blocks χ).bit (g • x) i - (E.blocks χ).bit x (i-χ g) := rfl

lemma height (g : G) (x : X) : (E.code χ add g x).ht = χ g := rfl

theorem law (g t : G) (x : X) :
    E.code χ add (g*t) x = E.code χ add g (t • x) * E.code χ add t x := by
  apply Wreath.ext
  · apply AddMonoidAlgebra.coeff_injective
    ext i
    rw [Wreath.mul_lamp,AddMonoidAlgebra.coeff_add,add_apply,shift_coeff,
      E.coeff,E.coeff,E.height,E.coeff,mul_smul,add,← sub_sub]
    abel
  · exact add g t

theorem kernel (g : G) (x : X) : E.code χ add g x = 1 ↔ g = 1 := by
  constructor
  · intro he
    have hh : χ g = 0 := congrArg Wreath.ht he
    apply E.free
    symm
    apply E.orbit_injective χ ⟨g,rfl⟩
    intro i
    have hc := E.coeff χ add g x i
    rw [he,Wreath.one_lamp,AddMonoidAlgebra.coeff_zero,zero_apply,
      hh,sub_zero] at hc
    exact (sub_eq_zero.mp hc.symm).symm
  · rintro rfl
    have h := E.law χ add 1 1 x
    rw [one_mul,one_smul] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)

variable [MeasurableConstSMul G X]

lemma measurable_code (g : G) : Measurable (E.code χ add g) := by
  apply measurable_to_countable'
  intro t
  have he : E.code χ add g ⁻¹' {t} =
      {x | χ g = t.ht ∧ ∀ i, (E.blocks χ).bit (g • x) i -
        (E.blocks χ).bit x (i-χ g) = t.lamp.coeff i} := by
    ext x
    change E.code χ add g x = t ↔ _
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ => rfl⟩
    · rintro ⟨hh,hc⟩
      exact Wreath.ext (AddMonoidAlgebra.coeff_injective (Finsupp.ext hc)) hh
  rw [he]
  apply Measurable.setOf
  exact measurable_const.and (Measurable.forall fun i =>
    (((E.meas_bit χ i).comp (measurable_const_smul g)).sub (E.meas_bit χ _)).eq
      measurable_const)

/-- For a pmp ergodic action, the construction meets the hypotheses on
transport with one constant label. The moment condition is separate. -/
def transport (μ : Measure X)
    (pmp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (erg : ∀ s : Set X, MeasurableSet s →
      (∀ g : G, (fun x : X => g • x) ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0) :
    Transport G Bits μ where
  pmp := pmp
  erg := erg
  C := E.code χ add
  meas := E.measurable_code χ add
  law := E.law χ add
  label := fun _ => 0
  ml := measurable_const
  finite := Filter.Eventually.of_forall fun x =>
    (Set.finite_singleton 1).subset fun g hg => (E.kernel χ add g x).mp hg.1

end Exhaustion
end LampSpeed.Binary
