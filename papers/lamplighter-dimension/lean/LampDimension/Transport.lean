import LampDimension.Families
import LampDimension.Measures

/-! # §5.3. Push the finite family probabilities to their chosen points -/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

variable {R : ℕ} {ι : Type} [Fintype ι]

theorem Kernel.positive_difference (p : Kernel R) (x y : W) :
    let f (z : W) := if p.w y z ≤ p.w x z then (1:ℝ) else 0
    p.tv x y = p.avg x f - p.avg y f := by
  intro f
  let T := p.S x ∪ p.S y
  have a : p.S x ⊆ T := subset_union_left
  have c : p.S y ⊆ T := subset_union_right
  have eq : ∑ z ∈ T, (2*(p.w x z * f z - p.w y z * f z)) =
      ∑ z ∈ T, (|p.w x z - p.w y z| + (p.w x z - p.w y z)) := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : p.w y z ≤ p.w x z
    · simp only [f,h,ite_true,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · simp only [f,h,ite_false,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  rw [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,sum_sub_distrib,
    ← p.expand x f T a,← p.expand y f T c,← sum_subset a (fun z _ n => p.zero x z n),
    ← sum_subset c (fun z _ n => p.zero y z n),p.total,p.total] at eq
  unfold Kernel.tv
  unfold T at eq
  linarith

structure Assignment (ι : Type) [Fintype ι] (R : ℕ) where
  point : W → ι → W
  weight : W → ι → ℝ
  nonneg : ∀ x i, 0 ≤ weight x i
  total : ∀ x, ∑ i, weight x i = 1
  localize : ∀ x i, short R (x*(point x i)⁻¹)

namespace Assignment
variable (a : Assignment ι R)

def support (x : W) := univ.image (a.point x)
def mass (x z : W) := ∑ i, if z = a.point x i then a.weight x i else 0

theorem push (x : W) (f : W → ℝ) :
    ∑ z ∈ a.support x, a.mass x z * f z = ∑ i, a.weight x i * f (a.point x i) := by
  unfold mass support
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (a.point x i) (mem_image_of_mem _ (mem_univ i))]
  · simp
  exact fun z _ e => by simp [e]

def kernel : Kernel R where
  S := a.support
  w := a.mass
  nonneg x z := sum_nonneg fun i _ => by split; exacts [a.nonneg _ _,le_rfl]
  zero x z miss := sum_eq_zero fun i _ => ite_eq_right fun eq =>
    miss (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
  total x := by simpa [a.total] using a.push x (fun _ => 1)
  inside x z mem := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact a.localize _ i

def avg (x : W) (f : W → ℝ) := ∑ i, a.weight x i * f (a.point x i)

theorem test_close {x y : W}
    (good : ∀ f : W → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      a.avg x f - a.avg y f ≤ 1/2) :
    a.kernel.tv x y ≤ 1/2 := by
  let f := fun z => if a.mass y z ≤ a.mass x z then (1:ℝ) else 0
  have h := good f fun z => by unfold f; split <;> norm_num
  unfold avg at h
  rw [← a.push,← a.push] at h
  rw [a.kernel.positive_difference]
  exact h

theorem tv_comm (p : Kernel R) (x y : W) : p.tv x y = p.tv y x := by
  unfold Kernel.tv
  rw [union_comm]
  congr 1
  exact sum_congr rfl fun _ _ => abs_sub_comm _ _

end Assignment
end LampDimension
