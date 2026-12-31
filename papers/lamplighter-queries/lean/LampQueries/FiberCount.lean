import LampQueries.Probability

/-! # §5. Count a fiber by injecting a copy of it into each fiber -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Box

theorem fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (i : β) (transport : ∀ j : β, ∃ u : α → α, Function.Injective u ∧
      ∀ a, f a = i → f (u a) = j) :
    Fintype.card β * (univ.filter (fun x => f x = i)).card ≤ Fintype.card α := by
  let A := fun j => univ.filter (fun x => f x = j)
  have h (j) : (A i).card ≤ (A j).card := by
    obtain ⟨u,hu,h⟩ := transport j
    exact card_le_card_of_injOn u (fun a ha => mem_filter.mpr ⟨mem_univ _,
      h a (mem_filter.mp ha).2⟩) (Set.injOn_of_injective hu)
  have b := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_const,card_univ,smul_eq_mul] at b
  refine b.trans_eq ?_
  unfold A
  have eq (j : β) : (univ.filter fun x => f x = j).card =
      ∑ x, if f x = j then 1 else 0 := by simp
  simp_rw [eq]
  rw [sum_comm]
  simp

end LampQueries.Box
