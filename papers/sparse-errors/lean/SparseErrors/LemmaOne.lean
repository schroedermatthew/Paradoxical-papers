import SparseErrors.Distinct
import SparseErrors.Reverse

/-! # §2. Lemma 1, with the individual probability at every recipient -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open Experiment Accounting

/-- Lemma 1 uses variable incoming bounds instead of a single reciprocal integer. -/
structure VariableTransfer (S : Finset G) (C A : Set X) (q : X → ℝ) (m : X → X → ℝ) : Prop where
  subset : C ⊆ A
  nonneg : ∀ x y, 0 ≤ m x y
  support : ∀ x y, m x y ≠ 0 → x ∈ C ∧ y ∈ A ∧ ∃ g ∈ S, g • x = y
  row : ∀ x, ∑ y ∈ S.image (· • x), m x y = if x ∈ C then 1 else 0
  col : ∀ y, ∑ x ∈ S.image (fun g => g⁻¹ • y), m x y ≤ if y ∈ A then q y else 0
  regular : Good (Function.uncurry m)

theorem Accounting.Flow.variableTransfer {S : Finset G} {p q : X → ℝ} (f : Flow S p q)
    {A C : Set X} (b : X → ℝ) (sub : C ⊆ A) (gp : Good p) (np : ∀ x, 0 ≤ p x)
    (hp : ∀ x, p x = if x ∈ C then 1 else 0)
    (hq : ∀ y, q y = if y ∈ A then b y else 0) : ∃ m, VariableTransfer S C A b m := by
  refine ⟨fun x y => p x * f.a x y,sub,fun x y => mul_nonneg (np x) (f.nn x y),
    ?_,?_,fun y => (f.col y _).trans_eq (hq y),
    (gp.comp (measurable_fst (β := X))).mul f.good⟩
  · intro x y e
    refine ⟨?_,?_,Finset.mem_image.mp (f.supp _ _ (right_ne_zero_of_mul e))⟩
    · by_contra no
      simp [hp,no] at e
    · by_contra no
      have t := f.col y {x}
      rw [Finset.sum_singleton,hq,ite_eq_right no] at t
      exact e (le_antisymm t (mul_nonneg (np x) (f.nn x y)))
  · intro x
    rw [← Finset.mul_sum,f.row,mul_one,hp]

variable [StandardBorelSpace X] [MeasurableConstSMul G X]
variable {P : Type} [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Lemma 1. For a finite alphabet the Borel hypothesis is a separate
test for each fixed input tuple. Only centers in A matter. The initial
mean uses independent labels on distinct sites, even in nonfree actions. -/
theorem lemma1 (R : Finset G) (one : 1 ∈ R) (A : Set X) (ma : MeasurableSet A)
    (F : X → (↥R → P) → Prop) (mf : ∀ l, Measurable fun x => x ∈ A ∧ F x l) :
    ∃ v : X → P, Measurable v ∧ ∃ m, VariableTransfer ((R⁻¹ * R) ^ (R * R⁻¹).card)
      {x | x ∈ A ∧ F x (fun g => v (g.val • x))} A (Experiment.initial R F) m := by
  obtain ⟨u,mu,uniq⟩ := colors (X := X) R one
  let H (x : X) (v : X → P) := x ∈ A ∧ F x (fun g => v (g.val • x))
  have reg (v) (mv : Measurable v) : Measurable fun x => H x v :=
    test_measurable (R := R) (F := fun x l => x ∈ A ∧ F x l) mf v mv
  have loc (x) (_ : x ∈ A) (v w : X → P) (e : ∀ g ∈ R, v (g • x) = w (g • x)) :
      H x v ↔ H x w := by
    have eq : (fun a : ↥R => v (a.val • x)) = fun a => w (a.val • x) :=
      funext fun a => e _ a.prop
    unfold H
    rw [eq]
  obtain ⟨v,mv,p,g,nn,fst,endp,d⟩ := successive one ma mu uniq reg loc _ le_rfl
  obtain ⟨f⟩ := run p g nn _ _ d
  refine ⟨v,mv,f.variableTransfer _ (fun _ h => h.1) (g _) (nn _) ?_ ?_⟩
  · intro x
    rw [endp,last]
    simp [bit,masked,H]
  · intro y
    rw [fst]
    by_cases h : y ∈ A
    · simpa only [masked,H,h,true_and,ite_true,Function.comp_apply] using independent_sites uniq F y
    simp [masked,h,bit,mean]

end SparseErrors
