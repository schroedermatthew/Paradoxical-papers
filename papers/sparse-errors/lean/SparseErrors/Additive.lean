import SparseErrors.Charge

/-! # §4.2. Finite additivity is sufficient for a single error set -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open Accounting
namespace Charge

variable {μ : Charge X}

theorem evaluate (μ : Charge X) {f : X → ℝ} (s : Finset ℝ) (h : ∀ x, f x ∈ s) :
    μ.I f = ∑ v ∈ s, v * μ.p {x | f x = v} := by
  have g : (Set.range f).Finite := s.finite_toSet.subset (by rintro _ ⟨x,rfl⟩; exact h x)
  rw [I,dite_eq_left g]
  apply Finset.sum_subset
  · intro v hv
    obtain ⟨x,rfl⟩ := g.mem_toFinset.mp hv
    exact h x
  intro v _ no
  have e : {x | f x = v} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    no (g.mem_toFinset.mpr ⟨x,hx⟩)
  rw [e,μ.empty,mul_zero]

theorem constant (μ : Charge X) (r : ℝ) : μ.I (fun _ => r) = r := by
  rw [μ.evaluate {r} (fun _ => Finset.mem_singleton_self _)]
  simp [μ.whole]

theorem indicator (μ : Charge X) (C : Set X) :
    μ.I (fun x => if x ∈ C then (1 : ℝ) else 0) = μ.p C := by
  rw [μ.evaluate {0,1} (by intro x; split <;> simp)]
  simp [Finset.sum_insert]

theorem finite_sum (μ : Charge X) {J : Type} (s : Finset J) (w : J → X → ℝ)
    (gw : ∀ j, Good (w j)) :
    μ.I (fun x => ∑ j ∈ s, w j x) = ∑ j ∈ s, μ.I (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.constant]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [μ.plus (gw a) (Good.sum _ _ gw),ih]

def Preserved (G : Type) [Group G] [MulAction G X] (μ : Charge X) (A : Set X) :=
  ∀ (g : G) (D : Set X), MeasurableSet D → D ⊆ inside A g →
    μ.p D = μ.p {y | g⁻¹ • y ∈ D}

variable [MeasurableEq X] [MeasurableConstSMul G X]
variable {L : Finset G} {C A : Set X} {m : X → X → ℝ} {h : ℕ}

theorem estimate (inv : Preserved G μ A) (t : BorelTransfer L C A h m) :
    μ.p C ≤ 1 / (h : ℝ) := by
  let w := share L m
  have g (l) : Good (w l) := by
    obtain ⟨Q,hq⟩ := t.rational
    have gm : Good (Function.uncurry m) :=
      ⟨t.measurable,Q,fun z => hq _ _⟩
    exact Good.branch (measurable_first L l)
      (gm.comp (measurable_id.prodMk (measurable_const_smul l))) Good.zero
  let v (l : G) := fun y => w l (l⁻¹ • y)
  have b (l) : Good (v l) := (g l).comp (measurable_const_smul _)
  have change (l) : μ.I (w l) = μ.I (v l) := by
    let S := (finite_range (g l)).toFinset
    have hs (x) : w l x ∈ S := by simp [S]
    rw [μ.evaluate S hs,μ.evaluate S (fun y => hs (l⁻¹ • y))]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = 0
    · simp [hr]
    apply congrArg (r * ·)
    apply inv l _ ((g l).meas.eq measurable_const).setOf
    intro x hx
    have e : m x (l • x) ≠ 0 := by
      intro no
      exact hr ((show w l x = r from hx).symm.trans (by simp [w,share,no]))
    have s := t.support _ _ e
    exact ⟨t.subset s.1,s.2.1⟩
  have row : (fun x => ∑ l ∈ L, w l x) = fun x => if x ∈ C then (1 : ℝ) else 0 :=
    funext t.toIsTransfer.outgoing
  rw [← μ.indicator C,← row,μ.finite_sum L w g,Finset.sum_congr rfl
    (fun l _ => change l),← μ.finite_sum L v b,← μ.constant (1/(h : ℝ))]
  apply μ.mono (Good.sum L v b)
  · simpa using Good.const (X := X) (1/(h : ℚ))
  intro y
  apply (t.toIsTransfer.incoming y).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  split <;> simp

theorem vanish (inv : Preserved G μ A) (mc : MeasurableSet C)
    (all : ∀ h : ℕ, 0 < h → ∃ L : Finset G, ∃ m, BorelTransfer L C A h m) :
    μ.p C = 0 := by
  refine le_antisymm ?_ (μ.nonneg _ mc)
  by_contra! pos
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / μ.p C)
  have pk := (one_div_pos.mpr pos).trans hk
  obtain ⟨L,m,t⟩ := all k (Nat.cast_pos.mp pk)
  exact ((one_div_lt pk pos).mpr hk).not_ge (estimate inv t)

end Charge
end SparseErrors
