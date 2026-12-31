import Paper8.FiberAssembly
import Paper8.FiberCode
import Paper8.FiberRows
import Paper8.FiberTests

/-! §8.3. Lemma 8 and its countable union consequence. -/

open Set
namespace Paper8
open Fiber

variable {P H : Type} [MetricSpace P] [CompactSpace P] [Group H] [Countable H]
    [MulAction H P] [ContinuousConstSMul H P] {K : Set P} {d : ℕ}

/-- Lemma 8. Every point of K has a singleton fiber in at least one
of the d+1 compact metrizable zero-dimensional equivariant models. -/
theorem lemma8 (hc : IsCompact K) (hd : DimLE K d) :
    ∃ M : Fin (d+1) → Model H P, ∀ x ∈ K, ∃ i, (M i).single x := by
  let T (a : Fin (d+1) → H × ℕ) := test K a
  obtain ⟨f,ok,den⟩ := dense_rows T (open_test hc) (dense_test hc hd)
  choose M hM using fun j => binary_model (H := H) (fun n => f (j,n)) (separates (den j))
  refine ⟨M,fun x hx => ?_⟩
  by_contra! bad
  have miss (j : Fin (d+1)) : ∃ h : H, ∃ n, f (j,n) (h • x) = 0 := by
    by_contra! nonzero
    exact bad j (hM j x nonzero)
  choose g n eq using miss
  exact ok (fun j => (g j,n j)) x hx (funext eq)

/-- A countable union of compact subsets of finite covering
dimension. Dimensions may be unbounded. -/
def Fiber.CountableDim {P : Type} [MetricSpace P] (C : Set P) : Prop :=
  ∃ (K : ℕ → Set P) (d : ℕ → ℕ), C = ⋃ n, K n ∧
      ∀ n, IsCompact (K n) ∧ DimLE (K n) (d n)

theorem Fiber.CountableDim.models (h : CountableDim K) : Modeled H K := by
  obtain ⟨S,d,rfl,hs⟩ := h
  exact modeled_of_union S d (fun _ hx => mem_iUnion.mp hx)
    (fun n => lemma8 (hs n).1 (hs n).2)

end Paper8
