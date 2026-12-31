import Paper6.FlowGraph
import Paper6.FlowCompletion

/-! # §7.1. Completion on the arrows of §4.1

All sets and sums below are read at the root. A translated input supplies
the corresponding sets and sums at any vertex. The same definitions work
with the finite protected sets and their increasing union.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n ℓ : ℕ} (A : Graph Γ X n ℓ) (P : Set X)

/-- Variables are nonloops joining two exterior vertices. -/
def available (x : X) : Finset (Fin n) :=
  univ.filter fun i => x ∉ P ∧ A.step i x ≠ 1 ∧ A.step i x • x ∉ P

def arriving (x : X) : Finset A.Candidate :=
  (A.incoming x).filter fun e => e.1 ∈ A.available P (A.source e x)

/-- Local input from (14), after the prescribed incident values have been
read. The residual is the required divergence minus their divergence.
In Case I |r| ≤ (1+h)C suffices, and in Case II C = 1. -/
structure Exterior where
  C : ℤ
  pos : 1 ≤ C
  q : ℕ
  h : ℕ
  large : q + 1 + h + ℓ + 2 ≤ n - ℓ - h
  blocked : ∀ x ∉ P, (univ.filter fun i => A.step i x • x ∈ P).card ≤ h
  r : X → ℤ
  inside : ∀ x ∈ P, r x = 0
  outside : ∀ x ∉ P, |r x| ≤ ((q : ℤ) + 1 + h) * C

namespace Exterior
variable {A P} (D : A.Exterior P)

/-- At most ℓ loops and h protected targets are lost. -/
theorem many (x : X) (hx : x ∉ P) :
    D.q + 1 + D.h + ℓ + 2 ≤ (A.available P x).card := by
  let L := univ.filter fun i => A.endAt x 1 i = 1
  let B := univ.filter fun i => A.step i x • x ∈ P
  have hs : (univ : Finset (Fin n)) ⊆ A.available P x ∪ (L ∪ B) := by
    intro i _
    by_cases h : A.step i x = 1
    · exact mem_union_right _ (mem_union_left _ (by simp [L,endAt,h]))
    by_cases b : A.step i x • x ∈ P
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,b⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx,h,b⟩)
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le L B) _))
  have hl : L.card ≤ ℓ := A.loops_le x 1
  have hb : B.card ≤ D.h := D.blocked x hx
  have := D.large
  rw [card_univ,Fintype.card_fin] at hh
  omega

include D in
theorem nonempty (x : X) (hx : x ∉ P) : (A.available P x).Nonempty :=
  card_pos.mp (by have := D.many x hx; omega)

theorem empty (A : Graph Γ X n ℓ) (x : X) (hx : x ∈ P) : A.available P x = ∅ := by
  simp [available,hx]

theorem arriving_empty (A : Graph Γ X n ℓ) (x : X) (hx : x ∈ P) : A.arriving P x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨hin,hvar⟩ := mem_filter.mp he
  have h := (mem_filter.mp hin).2
  have ho := (mem_filter.mp hvar).2.2.2
  rw [h,source,smul_inv_smul] at ho
  exact ho hx

/-- The numerical bound in §7.1 includes the cost of reserving one arrow. -/
theorem room (x : X) (he : (A.available P x).Nonempty) :
    |D.r x| + (A.arriving P x).card * D.C + 1 ≤ (rest (A.available P x)).card * D.C := by
  have hx : x ∉ P := (mem_filter.mp he.choose_spec).2.1
  have ha : (A.arriving P x).card ≤ ℓ :=
    (card_le_card (filter_subset _ _)).trans (A.incoming_le x)
  have hb := D.many x hx
  have hc : (D.q : ℤ) + 1 + D.h + (A.arriving P x).card + 1 ≤ (rest (A.available P x)).card := by
    simp only [rest,dite_eq_left he,card_erase_of_mem (min'_mem _ he)]
    omega
  have ht := mul_le_mul_of_nonneg_right hc (show 0 ≤ D.C from by have := D.pos; omega)
  rw [add_mul,add_mul,one_mul] at ht
  have := D.outside x hx
  have := D.pos
  omega

/-- The remaining task is exactly the simultaneous update problem. -/
def problem : Problem X A.Candidate n where
  C := D.C
  pos := D.pos
  slots := A.available P
  incoming := A.arriving P
  src := A.source
  label := Prod.fst
  residual := D.r
  inactive x h := by
    have hx : x ∈ P := by
      by_contra h'
      exact (D.nonempty x h').ne_empty h
    exact ⟨arriving_empty A x hx,D.inside x hx⟩
  room := D.room

/-- Read any root assignment at arbitrary vertices. -/
def row (bit : X → Bool) (x : X) (v : Γ) (i : Fin n) : ℤ :=
  D.problem.solution bit (v⁻¹ • x) i

theorem row_eqv (bit : X → Bool) (x : X) (g v : Γ) (i : Fin n) :
    D.row bit (g • x) (g*v) i = D.row bit x v i := by
  simp [row,mul_smul]

theorem row_bound (bit : X → Bool) (x : X) (v : Γ) (i : Fin n) :
    |D.row bit x v i| ≤ D.C := D.problem.solution_bound bit _ _

/-- A prescribed bit is visible on the first variable arrow. -/
theorem row_bit (bit : X → Bool) (x : X) (v : Γ) (hx : v⁻¹ • x ∉ P) :
    D.row bit x v ((A.available P (v⁻¹ • x)).min' (D.nonempty _ hx)) =
      (bit (v⁻¹ • x)).toNat := D.problem.solution_reserved bit _ _

theorem row_off (bit : X → Bool) (x : X) (v : Γ) (i : Fin n)
    (hi : i ∉ A.available P (v⁻¹ • x)) : D.row bit x v i = 0 :=
  D.problem.solution_off bit _ _ hi

/-- Sum over all incoming slots, including any inactive ones.
The latter have value zero. -/
theorem root_balance (bit : X → Bool) (x : X) :
    (∑ i, D.problem.solution bit x i) -
      (∑ e ∈ A.incoming x, D.problem.solution bit (A.source e x) e.1) = D.r x := by
  have outEq : ∑ i ∈ A.available P x, D.problem.solution bit x i =
      ∑ i, D.problem.solution bit x i :=
    sum_subset (subset_univ _) fun i _ hi => D.problem.solution_off bit x i hi
  have inEq : ∑ e ∈ A.arriving P x, D.problem.solution bit (A.source e x) e.1 =
      ∑ e ∈ A.incoming x, D.problem.solution bit (A.source e x) e.1 := by
    refine sum_subset (filter_subset _ _) fun e he h => ?_
    exact D.problem.solution_off bit _ _ (fun hm => h (mem_filter.mpr ⟨he,hm⟩))
  rw [← outEq,← inEq]
  exact D.problem.balance bit x

/-- Divergence of the extra arrows at an arbitrary site. -/
theorem row_balance (bit : X → Bool) (x : X) (v : Γ) :
    (∑ i, D.row bit x v i) -
      (∑ e ∈ A.incoming (v⁻¹ • x), D.row bit x (v*e.2.val) e.1) = D.r (v⁻¹ • x) := by
  simpa only [row,mul_inv_rev,mul_smul,source] using D.root_balance bit (v⁻¹ • x)

section Borel
variable [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul Γ X]

theorem available_measurable (A : Graph Γ X n ℓ) (hP : MeasurableSet P) :
    Measurable (A.available P) := by
  refine measurable_finset_iff.mpr fun i => ?_
  simp only [available,mem_filter,mem_univ,true_and]
  have ht : Continuous fun x => A.step i x • x := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    apply (continuous_const_smul (A.step i x)).continuousAt.congr
    filter_upwards [(A.lc i).eventually_eq x] with y hy
    simp [hy]
  have h1 := ((A.lc i).isClopen_fiber 1).isOpen.measurableSet
  exact (measurableSet_setOfPred.mp hP.compl).and
    ((measurableSet_setOfPred.mp h1.compl).and
      (measurableSet_setOfPred.mp (ht.measurable hP.compl)))

theorem arriving_measurable (A : Graph Γ X n ℓ) (hP : MeasurableSet P) :
    Measurable (A.arriving P) := by
  refine measurable_finset_iff.mpr fun e => ?_
  have hm := (continuous_const_smul (T := X) e.2.val⁻¹).measurable
  have hi := ((A.lc e.1).isClopen_fiber e.2.val).isOpen.measurableSet
  simp only [arriving,incoming,mem_filter,mem_univ,true_and]
  exact (measurableSet_setOfPred.mp (hm hi)).and
    ((measurable_finset_iff.mp (available_measurable A hP) e.1).comp hm)

theorem row_measurable (bit : X → Bool) (hP : MeasurableSet P)
    (hr : Measurable D.r) (hb : Measurable bit) :
    Measurable (D.row bit) := by
  have h : D.problem.BorelInput bit :=
    ⟨available_measurable A hP, arriving_measurable A hP,
      fun e => (continuous_const_smul e.2.val⁻¹).measurable, hr, hb⟩
  exact Measurable.of_eval fun v =>
    (D.problem.solution_measurable bit h).comp (continuous_const_smul v⁻¹).measurable

end Borel
end Exterior
end Paper6.Flow.Graph
