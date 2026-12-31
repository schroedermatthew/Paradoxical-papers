import FiniteSeries.Subgroups
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # §5.2. Rational spans of abelianizations -/

noncomputable section
namespace FiniteSeries.Rational
open Set TensorProduct
open scoped Classical
variable {G P : Type} [Group G] [Group P]

abbrev Space (G : Type) [Group G] := ℚ ⊗[ℤ] Additive (Group.Abelianization G)

def vector (x : G) : Space G :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of x)

theorem v_mul (a b : G) : vector (a*b) = vector a + vector b := by
  unfold vector
  rw [map_mul,← tmul_add]
  rfl

theorem v_one : vector (1 : G) = 0 := by
  unfold vector
  rw [map_one]
  exact tmul_zero _ _

theorem v_inv (a : G) : vector a⁻¹ = -vector a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← v_mul,inv_mul_cancel,v_one]

theorem v_torsion (x : G) (e : IsOfFinOrder x) : vector x = 0 := by
  obtain ⟨n,p,h⟩ := e.exists_pow_eq_one
  have v (k : ℕ) : vector (x^k) = k • vector x := by
    induction k with
    | zero => rw [pow_zero,zero_smul,v_one]
    | succ k ih => rw [pow_succ,v_mul,ih,add_smul,one_smul]
  have s : (n : ℚ) • vector x = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← v,h,v_one]
  exact (smul_eq_zero.mp s).resolve_left (Nat.cast_ne_zero.mpr p.ne')

theorem span_full (Y : Submodule ℚ (Space G)) (h : ∀ x : G, vector x ∈ Y) : Y = ⊤ := by
  apply eq_top_iff.mpr
  intro w hw
  clear hw
  induction w using TensorProduct.inductionOn with
  | add _ _ a b => exact Y.add_mem a b
  | tmul q b =>
    obtain ⟨x,hx⟩ := Group.Abelianization.surjective_of G b.toMul
    have r := Y.smul_mem q (h x)
    unfold vector at r
    rw [smul_tmul',smul_eq_mul,mul_one,hx] at r
    exact r

/-- The kernel may be infinitely generated. Its torsion elements do not
contribute to the rational span. -/
theorem finite_rank (f : G →* P) (fg : Group.FG f.range)
    (t : ∀ x, f x = 1 → IsOfFinOrder x) : FiniteDimensional ℚ (Space G) := by
  obtain ⟨U,e⟩ := Subgroup.isMulFG_iff.mp fg
  have s : (↑U : Set P) ⊆ f '' Set.univ := by
    intro y h
    have m : y ∈ f.range := e ▸ Subgroup.subset_closure h
    obtain ⟨a,rfl⟩ := m
    exact ⟨_,Set.mem_univ a,rfl⟩
  obtain ⟨S,_,fin,b⟩ := U.finite_toSet.exists_subset_finite_image_eq s
  let Y := Submodule.span ℚ (vector '' S)
  have g : (Subgroup.closure S).map f = f.range := by
    rw [MonoidHom.map_closure,b,e]
  apply Module.Finite.of_fg_top
  apply Submodule.fg_def.mpr
  refine ⟨_,fin.image vector,span_full Y ?_⟩
  intro x
  obtain ⟨y,h,e⟩ := Subgroup.mem_map.mp (show f x ∈ (Subgroup.closure S).map f from
    g.ge ⟨x,rfl⟩)
  have eq := v_torsion _ (t (y*x⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel]))
  rw [v_mul,v_inv,← sub_eq_add_neg,sub_eq_zero] at eq
  rw [← eq]
  clear e eq
  induction h using Subgroup.closure_induction with
  | mem a ha => exact Submodule.subset_span (Set.mem_image_of_mem vector ha)
  | one => rw [v_one];exact Y.zero_mem
  | mul _ _ _ _ i j => rw [v_mul];exact Y.add_mem i j
  | inv _ _ i => rw [v_inv];exact Y.neg_mem i

end FiniteSeries.Rational
