import FiniteSeries.Series
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # §1. Finite normal closures in FC factors and products of their conjugates -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

variable {P Q : Type} [Group P] [Group Q] {π : G →* Q}
    {ρ : G →* P} {M N : Subgroup G}

/-- The conjugacy set is taken inside the factor M/N. -/
def FC (N M : Subgroup G) [N.Normal] := ∀ u ∈ M,
  {q | ∃ a ∈ M, QuotientGroup.mk' N (a*u*a⁻¹) = q}.Finite

structure Block (M : Subgroup G) (ρ : G →* P) (A : Finset P) : Prop where
  one : 1 ∈ A
  mul : ∀ ⦃a b⦄, a ∈ A → b ∈ A → a*b ∈ A
  inv : ∀ ⦃a⦄, a ∈ A → a⁻¹ ∈ A
  sub : ∀ ⦃a⦄, a ∈ A → ∃ g ∈ M, ρ g = a

def Stable (M : Subgroup G) (ρ : G →* P) (A : Finset P) :=
  ∀ g ∈ M, ∀ a ∈ A, ρ g * a * (ρ g)⁻¹ ∈ A

variable {A B : Finset P}

/-- Take the normal closure of all of U at once. -/
theorem closure_block (loc : LocallyFinite π) (sub : M ≤ π.ker)
    (fc : ∀ u ∈ M, {q | ∃ a ∈ M, ρ (a*u*a⁻¹) = q}.Finite)
    (U : Finset G) (u : ∀ g ∈ U, g ∈ M) :
    ∃ A : Finset P, Block M ρ A ∧ Stable M ρ A ∧ ∀ g ∈ U, ρ g ∈ A := by
  let C (g) := {q | ∃ a ∈ M, ρ (a*g*a⁻¹) = q}
  let V := ⋃ g ∈ (↑U : Set G), C g
  have fv : V.Finite := U.finite_toSet.biUnion fun g h => fc _ (u g h)
  have sv : V ⊆ ρ '' (↑M : Set G) := by
    intro x hx
    obtain ⟨g,hg,a,ha,rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨_,M.mul_mem (M.mul_mem ha (u _ hg)) (M.inv_mem ha),rfl⟩
  obtain ⟨D,d,f,e⟩ := fv.exists_subset_finite_image_eq sv
  let H := Subgroup.closure V
  have fh : (↑H : Set P).Finite := by
    have m := (loc D f (fun _ h => sub (d h))).image ρ
    rw [← Subgroup.coe_map,MonoidHom.map_closure,e] at m
    exact m
  have sh : H ≤ M.map ρ := (Subgroup.closure_le _).mpr sv
  have st (b) (hb : b ∈ M) (x) (hx : x ∈ H) : ρ b*x*(ρ b)⁻¹ ∈ H := by
    induction hx using Subgroup.closure_induction with
    | mem x h =>
      obtain ⟨g,hg,a,ha,rfl⟩ := mem_iUnion₂.mp h
      apply Subgroup.subset_closure
      apply mem_iUnion₂.mpr
      exact ⟨g,hg,_,M.mul_mem hb ha,by simp only [map_mul,map_inv];group⟩
    | one => simp
    | mul x y _ _ a c =>
      rw [show ρ b*(x*y)*(ρ b)⁻¹ = ρ b*x*(ρ b)⁻¹*(ρ b*y*(ρ b)⁻¹) by group]
      exact H.mul_mem a c
    | inv x _ a =>
      rw [show ρ b*x⁻¹*(ρ b)⁻¹ = (ρ b*x*(ρ b)⁻¹)⁻¹ by group]
      exact H.inv_mem a
  obtain ⟨A,hA⟩ := fh.exists_finset
  refine ⟨A,⟨(hA _).mpr H.one_mem,fun _ _ a b => (hA _).mpr
    (H.mul_mem ((hA _).mp a) ((hA _).mp b)),fun _ a => (hA _).mpr
    (H.inv_mem ((hA _).mp a)),fun _ a => sh ((hA _).mp a)⟩,
    fun b hb x hx => (hA _).mpr (st b hb x ((hA _).mp hx)),?_⟩
  intro g hg
  exact (hA _).mpr (Subgroup.subset_closure (mem_iUnion₂.mpr ⟨g,hg,1,M.one_mem,by simp⟩))

theorem product (a : Block M ρ A) (st : Stable M ρ A) (b : Block M ρ B) :
    Block M ρ (A*B) := by
  refine ⟨Finset.mem_mul.mpr ⟨_,a.one,_,b.one,one_mul _⟩,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨e,he,f,hf,rfl⟩ := Finset.mem_mul.mp hy
    obtain ⟨g,hg,rfl⟩ := b.sub hd
    exact Finset.mem_mul.mpr ⟨_,a.mul hc (st _ hg _ he),_,b.mul hd hf,by group⟩
  · intro x hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨g,hg,rfl⟩ := b.sub hd
    exact Finset.mem_mul.mpr ⟨_,st _ (M.inv_mem hg) _ (a.inv hc),_,b.inv hd,
      by rw [map_inv];group⟩
  · intro x hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨g,hg,rfl⟩ := a.sub hc
    obtain ⟨k,hk,rfl⟩ := b.sub hd
    exact ⟨_,M.mul_mem hg hk,map_mul ..⟩

def conjugate (p : P) (A : Finset P) := A.image (fun x => p*x*p⁻¹)

theorem conj_block [M.Normal] (a : Block M ρ A) (st : Stable M ρ A) (w : G) :
    Block M ρ (conjugate (ρ w) A) ∧ Stable M ρ (conjugate (ρ w) A) := by
  refine ⟨⟨Finset.mem_image.mpr ⟨_,a.one,by simp⟩,?_,?_,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_,a.mul hc hd,by group⟩
  · intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,a.inv hc,by group⟩
  · intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g,hg,rfl⟩ := a.sub hc
    exact ⟨_,Subgroup.Normal.conj_mem _ hg w,by simp⟩
  intro g hg x hx
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨_,st _ (Subgroup.Normal.conj_mem _ hg w⁻¹) _ hc,
    by simp only [map_mul,map_inv];group⟩

end Paint
end FiniteSeries
