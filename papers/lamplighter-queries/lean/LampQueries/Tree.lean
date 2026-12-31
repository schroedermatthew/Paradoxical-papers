import LampQueries.Targets

/-! # §4. Binary query trees with a depth budget and unqueried addresses -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries

variable {α β : Type}

def branch (i : W) (f g : X → α) (x : X) := if x i then g x else f x

def visits (i : W) (d e : W → ℝ) (j : W) :=
  (if j = i then (1:ℝ) else 0) + (d j + e j)/2

/-- At a split the input bits still available on each branch are those
in F other than i. The two branch costs are averaged with fair weights. -/
inductive Tree : ℕ → Finset W → (X → α) → (W → ℝ) → Prop where
  | leaf (q : ℕ) (F : Finset W) (a : α) : Tree q F (fun _ => a) (fun _ => 0)
  | ask {q : ℕ} {F : Finset W} {i : W} {f g : X → α} {d e : W → ℝ} :
      i ∈ F → Tree q (F.erase i) f d → Tree q (F.erase i) g e →
      Tree (q+1) F (branch i f g) (visits i d e)

namespace Tree
variable {q : ℕ} {F : Finset W} {f : X → α} {d : W → ℝ} (h : Tree q F f d)
include h

theorem extend : Tree (q+1) F f d := by
  induction h with
  | leaf => exact leaf _ _ _
  | ask e _ _ a b => exact ask e a b

theorem map (code : α → β) : Tree q F (code ∘ f) d := by
  induction h with
  | leaf => exact leaf _ _ _
  | @ask q F i f g d e m _ _ a b =>
    have eq : code ∘ (branch i f g) = branch i (code ∘ f) (code ∘ g) := by
      funext x
      unfold Function.comp branch
      split <;> rfl
    rw [eq]
    exact ask m a b

theorem localize : Reads F f := by
  induction h with
  | leaf => exact fun _ _ _ => rfl
  | @ask q F i f g d e m _ _ a b =>
    intro x y p
    have sub (j) (hj : j ∈ F.erase i) := p j (mem_of_mem_erase hj)
    rw [branch,branch,p i m,a x y sub,b x y sub]

theorem bounds : (∀ x, 0 ≤ d x) ∧ (∀ x ∉ F, d x = 0) ∧ ∑ x ∈ F, d x ≤ q := by
  induction h with
  | leaf => simp
  | @ask q F i f g d e m _ _ a b =>
    refine ⟨fun j => ?_,fun j hj => ?_,?_⟩
    · have h := a.1 j
      have k := b.1 j
      unfold visits
      split <;> positivity
    · have ne : j ≠ i := by rintro rfl; contradiction
      have miss : j ∉ F.erase i := fun p => hj (mem_of_mem_erase p)
      simp [visits,ne,a.2.1 j miss,b.2.1 j miss]
    have l := sum_erase_add F d m
    have r := sum_erase_add F e m
    rw [a.2.1 i (notMem_erase _ _)] at l
    rw [b.2.1 i (notMem_erase _ _)] at r
    unfold visits
    rw [sum_add_distrib,← sum_div,sum_add_distrib,sum_ite_eq',ite_eq_left m,Nat.cast_succ]
    linarith [a.2.2,b.2.2]

end Tree
end LampQueries
