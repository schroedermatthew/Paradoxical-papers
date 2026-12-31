import ExceptionalSets.Transcendence
import Mathlib.Data.Finsupp.Encodable

/-! # §1. The lamplighter group in Laurent polynomial coordinates -/

noncomputable section
open Set LaurentPolynomial
open scoped Classical
namespace ExceptionalSets.Lamp

@[ext] structure W where
  f : Poly
  h : ℤ

instance : Countable W := by
  let g (w : W) : (ℤ →₀ ℤ) × ℤ := (w.f.coeff,w.h)
  have injg : Function.Injective g := by
    intro x y h
    exact W.ext (LaurentPolynomial.ext (fun i => congrArg (fun t => t.1 i) h)) (congrArg Prod.snd h)
  exact injg.countable

instance : Group W where
  mul x y := ⟨x.f + T x.h * y.f,x.h+y.h⟩
  one := ⟨0,0⟩
  inv x := ⟨-(T (-x.h)*x.f),-x.h⟩
  one_mul x := by
    apply W.ext
    · change 0 + T 0 * x.f = x.f
      rw [T_zero,one_mul,zero_add]
    · exact zero_add _
  mul_one x := by
    apply W.ext
    · change x.f + T x.h * 0 = _
      rw [mul_zero,add_zero]
    · exact add_zero _
  inv_mul_cancel x := by
    apply W.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
  mul_assoc x y z := by
    apply W.ext
    · change x.f + T x.h * y.f + T (x.h+y.h)*z.f =
        x.f + T x.h * (y.f + T y.h * z.f)
      rw [T_add,mul_add,mul_assoc,add_assoc]
    · exact add_assoc _ _ _

def shift (n : ℤ) : W := ⟨0,n⟩
def lamp (f : Poly) : W := ⟨f,0⟩

theorem shift_add (n m : ℤ) : shift (n+m) = shift n * shift m := by
  apply W.ext
  · change (0:Poly) = 0 + T n * 0
    rw [mul_zero,zero_add]
  · rfl

theorem lamp_add (f g : Poly) : lamp (f+g) = lamp f * lamp g := by
  apply W.ext
  · change f+g = f + T 0 * g
    rw [T_zero,one_mul]
  · rfl

theorem split (w : W) : w = lamp w.f * shift w.h := by
  apply W.ext
  · change w.f = w.f + T 0 * 0
    rw [mul_zero,add_zero]
  · exact (zero_add _).symm

theorem shift_conj (n : ℤ) (f : Poly) :
    shift n * lamp f * shift (-n) = lamp (f * T n) := by
  apply W.ext
  · change 0 + T n * f + T (n+0)*0 = f*T n
    rw [mul_zero,add_zero,zero_add,mul_comm]
  · exact (show n+0 + -n = 0 by omega)

/-- The commutators lie in the abelian subgroup of lamps. -/
theorem metabelian :
    ∃ A : Subgroup W, (∀ x y : W, x*y*x⁻¹*y⁻¹ ∈ A) ∧
      ∀ x ∈ A, ∀ y ∈ A, x*y = y*x := by
  let h : W →* Multiplicative ℤ :=
    ⟨⟨fun w => Multiplicative.ofAdd w.h,rfl⟩,fun _ _ => rfl⟩
  refine ⟨h.ker,fun x y => ?_,fun x hx y hy => ?_⟩
  · change x.h+y.h + -x.h + -y.h = 0
    omega
  · change x.h = 0 at hx
    change y.h = 0 at hy
    apply W.ext
    · change x.f + T x.h * y.f = y.f + T y.h * x.f
      rw [hx,hy,T_zero,one_mul,one_mul,add_comm]
    · exact add_comm _ _

def gen (b : Bool) : W := if b then ⟨T 1,1⟩ else shift 1

theorem unit_lamp : (gen false)⁻¹ * gen true = lamp 1 := by
  apply W.ext
  · change -(T (-1)*0) + T (-1)*T 1 = (1:Poly)
    rw [mul_zero,neg_zero,zero_add,← T_add,neg_add_cancel,T_zero]
  · exact (show (-1:ℤ)+1 = 0 by norm_num)

theorem all_multiples (A : Subgroup W) (g : ℤ → W)
    (add : ∀ i j, g (i+j) = g i * g j) (one : g 1 ∈ A) (n : ℤ) : g n ∈ A := by
  have zero : g 0 = 1 := by
    have e := add 0 0
    rw [zero_add] at e
    exact mul_left_cancel ((mul_one (g 0)).trans e) |>.symm
  have neg : g (-1) ∈ A := by
    have h : g (-1) * g 1 = 1 := by rw [← add,neg_add_cancel,zero]
    rw [eq_inv_of_mul_eq_one_left h]
    exact A.inv_mem one
  induction n using Int.induction_on with
  | zero => rw [zero]; exact A.one_mem
  | succ i ih => rw [add]; exact A.mul_mem ih one
  | pred i ih => rw [sub_eq_add_neg,add]; exact A.mul_mem ih neg

theorem generated_by_pair : Subgroup.closure (range gen) = ⊤ := by
  let A := Subgroup.closure (range gen)
  have a : gen false ∈ A := Subgroup.subset_closure (mem_range_self false)
  have b : gen true ∈ A := Subgroup.subset_closure (mem_range_self true)
  have s : ∀ n, shift n ∈ A := all_multiples A shift shift_add a
  have c : ∀ k, lamp (C k) ∈ A := by
    apply all_multiples A (fun k => lamp (C k))
    · intro i j
      rw [map_add,lamp_add]
    · rw [map_one,← unit_lamp]
      exact A.mul_mem (A.inv_mem a) b
  have l (f : Poly) : lamp f ∈ A := by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [lamp_add]; exact A.mul_mem hf hg
    | C_mul_T n k =>
      rw [← shift_conj]
      exact A.mul_mem (A.mul_mem (s n) (c k)) (s (-n))
  apply top_unique
  intro w _
  rw [split w]
  exact A.mul_mem (l _) (s _)

#print axioms generated_by_pair
#print axioms metabelian
end ExceptionalSets.Lamp
