import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-! Integer coordinates on the abelian image of a finitely generated
normal subgroup. We need surjectivity only, so torsion and relations
among the generators cause no additional cases. -/
open Set
open scoped Classical Pointwise
namespace Paper9.Dim
variable {H : Type} [Group H] {N M : Subgroup H} [N.Normal]

structure Grid (N M : Subgroup H) [N.Normal] (I : Type) where
  χ : (I → ℤ) → H ⧸ N
  zero : χ 0 = 1
  add : ∀ x y, χ (x+y) = χ x * χ y
  neg : ∀ x, χ (-x) = (χ x)⁻¹
  into : ∀ x, ∃ u ∈ M, (u : H ⧸ N) = χ x
  onto : ∀ u ∈ M, ∃ x, χ x = (u : H ⧸ N)

theorem grid (fg : IsMulFG M)
    (comm : ∀ g ∈ M, ∀ h ∈ M, ((g*h : H) : H ⧸ N) = ((h*g : H) : H ⧸ N)) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Grid N M I) := by
  let π := QuotientGroup.mk' N
  let K := M.map π
  have c (a b : K) : a*b = b*a := by
    obtain ⟨g,hg,e⟩ := a.property
    obtain ⟨h,hh,d⟩ := b.property
    apply Subtype.ext
    change a.val * b.val = b.val * a.val
    rw [← e,← d,← map_mul,← map_mul]
    exact comm _ hg _ hh
  let : CommGroup K := { (inferInstance : Group K) with mul_comm := c }
  have : IsMulFG K := inferInstanceAs (IsMulFG (M.map π))
  obtain ⟨S,hS⟩ := Group.exists_of_isMulFG (G := K)
  let f (x : S → ℤ) : K := ∏ i : S, i.val ^ x i
  have zero : f 0 = 1 := by simp [f]
  have add (x y) : f (x+y) = f x * f y := by
    simp only [f,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]
  have neg (x) : f (-x) = (f x)⁻¹ := by
    apply mul_left_cancel (a := f x)
    rw [← add,add_neg_cancel,zero,mul_inv_cancel]
  have onto (k : K) : ∃ x, f x = k := by
    have hk : k ∈ Subgroup.closure (S : Set K) := hS ▸ Subgroup.mem_top k
    induction hk using Subgroup.closure_induction with
    | mem u h =>
      let j : S := ⟨u,h⟩
      refine ⟨fun i => if j = i then 1 else 0,?_⟩
      unfold f
      rw [Finset.prod_eq_single j]
      · simp [j]
      · intro i _ ne
        simp [Ne.symm ne]
      simp
    | one => exact ⟨0,zero⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨_,add x y⟩
    | inv a _ ha =>
      obtain ⟨x,rfl⟩ := ha
      exact ⟨_,neg x⟩
  refine ⟨S,inferInstance,fun x => (f x).val,congrArg Subtype.val zero,
    fun x y => congrArg Subtype.val (add x y),fun x => congrArg Subtype.val (neg x),
    fun x => (f x).property,?_⟩
  intro u hu
  obtain ⟨x,hx⟩ := onto ⟨π u,u,hu,rfl⟩
  exact ⟨x,congrArg Subtype.val hx⟩

end Paper9.Dim
