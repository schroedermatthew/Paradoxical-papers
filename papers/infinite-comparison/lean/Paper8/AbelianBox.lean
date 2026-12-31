import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §6.4. Partition a rational box according to denominator residues
and intervals of length R. Differences in one cell are integral
vectors of sup norm at most R. -/

namespace Paper8.Abelian
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ]

/-- After scaling, the coordinates are integers of absolute value at most R. -/
def Box (R : ℤ) (x : κ → ℚ) : Prop :=
  ∀ i, ∃ n : ℤ, x i = n ∧ |n| ≤ R

theorem finite_box (R : ℤ) : {x : κ → ℚ | Box R x}.Finite := by
  let e (v : κ → ↥(Finset.Icc (-R) R)) (i : κ) : ℚ := (v i).val
  apply (Set.finite_range e).subset
  intro x hx
  choose v he hb using (show Box R x from hx)
  exact ⟨fun i => ⟨v i,Finset.mem_Icc.mpr (abs_le.mp (hb i))⟩,funext fun i => (he i).symm⟩

omit [Fintype κ] in
theorem Box.neg {R : ℤ} {x : κ → ℚ} (h : Box R x) : Box R (-x) := by
  intro i
  obtain ⟨n,e,b⟩ := h i
  exact ⟨-n,by simp [e],by simpa using b⟩

abbrev Cell (κ : Type) (d C : ℤ) :=
  κ → ↥(Finset.Ico 0 d) × ↥(Finset.Icc (-C) C)

private theorem div_bound {n r c : ℤ} (hr : 0 < r) (h : |n| ≤ c*r) :
    n/r ∈ Finset.Icc (-c) c := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  exact Finset.mem_Icc.mpr ⟨(Int.le_ediv_iff_mul_le hr).mpr (by rwa [neg_mul]),
    Int.ediv_le_of_le_mul hr hi⟩

private theorem close {a b r : ℤ} (hr : 0 < r) (h : a/r = b/r) : |a-b| ≤ r := by
  have ea := Int.ediv_mul_add_emod a r
  have eb := Int.ediv_mul_add_emod b r
  rw [h] at ea
  have := Int.emod_lt_of_pos a hr
  have := Int.emod_lt_of_pos b hr
  have := Int.emod_nonneg a hr.ne'
  have := Int.emod_nonneg b hr.ne'
  rw [abs_le]
  constructor <;> omega

omit [Fintype κ] in
/-- The set of cells depends only on d and C, not on the radius. -/
theorem cells {D : Type} (x : D → κ → ℚ) {d C R : ℤ} (hd : 0 < d) (hr : 0 < R)
    (h : ∀ a, Box (C * (d*R)) ((d:ℚ) • x a)) :
    ∃ code : D → Cell κ d C, ∀ a b, code a = code b → Box R (x a - x b) := by
  choose n en hn using fun a i => h a i
  let code (a : D) (i : κ) : ↥(Finset.Ico 0 d) × ↥(Finset.Icc (-C) C) :=
    (⟨n a i % d,Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩⟩,
      ⟨n a i / (d*R),div_bound (mul_pos hd hr) (hn a i)⟩)
  refine ⟨code,fun a b he i => ?_⟩
  have he₁ : n a i % d = n b i % d := congrArg (fun y => y.1.val) (congrFun he i)
  have he₂ : n a i / (d*R) = n b i / (d*R) := congrArg (fun y => y.2.val) (congrFun he i)
  refine ⟨n a i / d - n b i / d,?_,close hr (by
    rw [Int.ediv_ediv_of_nonneg hd.le,Int.ediv_ediv_of_nonneg hd.le,he₂])⟩
  have eq : n a i - n b i = d * (n a i / d - n b i / d) := by
    rw [mul_sub]
    have ha := Int.mul_ediv_add_emod (n a i) d
    have hb := Int.mul_ediv_add_emod (n b i) d
    omega
  apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by exact_mod_cast hd.ne')
  rw [Pi.sub_apply,mul_sub]
  exact (congrArg₂ (· - ·) (en a i) (en b i)).trans (by exact_mod_cast eq)

end
end Paper8.Abelian
