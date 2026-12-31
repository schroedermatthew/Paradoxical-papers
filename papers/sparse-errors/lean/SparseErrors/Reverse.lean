import SparseErrors.Block
import SparseErrors.Conditional

/-! # §2. From the color inequalities (5) to Borel transfers and Theorems A and B -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Accounting

theorem run [MeasurableEq X] [MeasurableConstSMul G X] (p : ℕ → X → ℝ)
    (good : ∀ i, Good (p i)) (nn : ∀ i x, 0 ≤ p i x) (S : Finset G) (b : ℕ)
    (step : ∀ i, i < b → ∃ R : Approximation X S, ∀ x, total R (p (i+1)) x ≤ total R (p i) x) :
    Nonempty (Flow (S^b) (p b) (p 0)) := by
  induction b with
  | zero =>
    rw [pow_zero]
    exact ⟨Flow.identity G _ (nn 0)⟩
  | succ n ih =>
    obtain ⟨g⟩ := ih (fun i h => step i (by omega))
    obtain ⟨R,d⟩ := step n (by omega)
    rw [pow_succ]
    exact ⟨Flow.compose (transition R _ _ (good n) (nn _) (nn _) d) g⟩

theorem Flow.transfer {S : Finset G} {p q : X → ℝ} (f : Flow S p q)
    {A C : Set X} {h : ℕ} (hh : 0 < h) (sub : C ⊆ A) (gp : Good p) (np : ∀ x, 0 ≤ p x)
    (hp : ∀ x, p x = if x ∈ C then 1 else 0)
    (hq : ∀ y, q y ≤ (if y ∈ A then 1 else 0) / h) : ∃ m, BorelTransfer S C A h m := by
  have g := (gp.comp (measurable_fst (β := X))).mul f.good
  obtain ⟨Q,hQ⟩ := g.finite
  refine ⟨fun x y => p x * f.a x y,⟨⟨hh,sub,fun x y => mul_nonneg (np x) (f.nn x y),
    ?_,?_,fun y => (f.col y _).trans (hq y)⟩,g.meas,Q,fun x y => hQ (x,y)⟩⟩
  · intro x y e
    refine ⟨?_,?_,Finset.mem_image.mp (f.supp _ _ (right_ne_zero_of_mul e))⟩
    · by_contra no
      simp [hp,no] at e
    · by_contra no
      have b := (f.col y {x}).trans (hq y)
      simp only [Finset.sum_singleton,ite_eq_right no,zero_div] at b
      exact e (le_antisymm b (mul_nonneg (np x) (f.nn x y)))
  · intro x
    rw [← Finset.mul_sum,f.row,mul_one,hp]

end Accounting

open Accounting Priority MeasureTheory

/-- Remaining finite-label input. The rates and the partition into blocks
at each step must satisfy (5). No transfer or transition kernel is assumed. -/
def Priority.Fixing (G X : Type) [Group G] [MulAction G X] [MeasurableSpace X] :=
  ∀ (R : Finset G), 1 ∈ R → ∀ (J h : ℕ), 0 < J → 0 < h →
  ∀ (A : Set X), MeasurableSet A →
  ∀ F : (x : X) → (↥(keys R x) → Fin J) → Prop,
    (∀ u : X × ℕ → Fin J, (∀ i, Measurable fun x => (u (x,i)).val) →
      Measurable fun x => F x (fun t => u t.val)) →
    (∀ x, h * (Finset.univ.filter (F x)).card ≤ Fintype.card (↥(keys R x) → Fin J)) →
      ∃ u : X × ℕ → Fin J, (∀ i, Measurable fun x => (u (x,i)).val) ∧
        ∃ p : ℕ → X → ℝ, (∀ i, Good (p i)) ∧ (∀ i x, 0 ≤ p i x) ∧
          (∀ x, p 0 x ≤ (if x ∈ A then 1 else 0) / h) ∧
          (∀ x, p (R * R⁻¹).card x = if x ∈ {z | z ∈ A ∧ F z (fun t => u t.val)} then 1 else 0) ∧
          ∀ i, i < (R * R⁻¹).card → ∃ W : Approximation X (R⁻¹ * R),
            ∀ x, total W (p (i+1)) x ≤ total W (p i) x

variable [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem Priority.Fixing.labeling (f : Fixing G X) : Labeling G X := by
  intro R one J h pos hh A ma F mf prob
  obtain ⟨u,mu,p,g,n,b,e,d⟩ := f R one J h pos hh A ma F mf prob
  obtain ⟨t⟩ := run p g n _ _ d
  refine ⟨u,mu,t.transfer hh (fun _ hc => hc.1) (g _) (n _) ?_ b⟩
  intro x
  rw [e]
  split_ifs <;> rfl

variable [Countable G]

theorem theoremsAB_of_fixing {B : ℕ → Finset G} (f : LeftFolner B)
    (label : Priority.Fixing G X)
    (A : ℕ → Set X) (h0 : A 0 = Set.univ) (ha : ∀ i, MeasurableSet (A i)) :
    ∃ F : X → X → Prop, Equivalence F ∧ BorelRel F ∧ Hyperfinite F ∧
      (∀ x y, F x y → y ∈ MulAction.orbit G x) ∧
      (∀ i (S : Finset G) (h : ℕ), 0 < h → ∃ L : Finset G, ∃ m,
        BorelTransfer L (A i ∩ errors F S) (A i) h m ∧
        ∀ Y : Finset X, ↑Y ⊆ A i ∩ errors F S → h * Y.card ≤ ((L • Y).filter (· ∈ A i)).card) ∧
      (∀ (S : Finset G) (B : ℕ → Finset G), LeftFolner B →
        Tendsto (fun j => density (errors F S) (B j)) atTop (𝓝 0)) ∧
      ∃ Z : Set X, (∀ x, x ∈ Z ↔ {y | F x y} = MulAction.orbit G x) ∧
        MeasurableSet Z ∧ (∀ (g : G) x, x ∈ Z → g • x ∈ Z) ∧
        (∀ i (ν : Measure X) [IsProbabilityMeasure ν], ν (A i) = 1 →
          PartialInvariant G (A i) ν → ν (A i ∩ Z) = 1) ∧
        Hyperfinite (fun x y : Z => y.val ∈ MulAction.orbit G x.val) := by
  exact theoremsAB_of_labeling f label.labeling A h0 ha

end SparseErrors
