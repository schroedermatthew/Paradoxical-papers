import LampQueries.Tree

/-! # §4. Deterministic strategies on finite answer histories -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries

/-- A strategy returns an answer or names its next coordinate. Repeated
queries and strategies with infinite branches are both allowed. -/
abbrev Strategy (α : Type) := List Bool → α ⊕ W

namespace Strategy
variable {α : Type} {x y : X} {p : Strategy α} {U V : Set W} {k q : ℕ} {z : α}

def after (p : Strategy α) (b : Bool) : Strategy α := fun t => p (b::t)

/-- A finite computation which stays in U, uses k queries and returns z. -/
inductive Run (x : X) (U : Set W) : Strategy α → ℕ → α → Prop
  | stop {p : Strategy α} {z : α} : p [] = .inl z → Run x U p 0 z
  | read {p : Strategy α} {i : W} {k : ℕ} {z : α} : p [] = .inr i → i ∈ U →
      Run x U (after p (x i)) k z → Run x U p (k+1) z

theorem Run.agree (r : Run x U p k z) (eq : ∀ i ∈ U, x i = y i) :
    Run y U p k z := by
  induction r with
  | stop m => exact .stop m
  | @read p i k z h mem _ ih =>
    exact .read h mem (by rw [← eq i mem]; exact ih)

def cut (d : α) : ℕ → Strategy α → X → α
  | 0, p, _ => match p [] with
    | .inl z => z
    | .inr _ => d
  | q+1, p, x => match p [] with
    | .inl z => z
    | .inr i => cut d q (after p (x i)) x

theorem Run.capped (r : Run x U p k z) (d : α) (small : k ≤ q) :
    cut d q p x = z := by
  induction r generalizing q with
  | stop h => cases q <;> simp [cut,h]
  | @read p i k z h _ _ ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [cut,h]
      exact ih (by omega)

theorem Run.unique {l : ℕ} {a : α} (r : Run x U p k z) (s : Run x V p l a) : z = a :=
  (r.capped z (le_max_left k l)).symm.trans (s.capped z (le_max_right k l))

theorem complete (d : α) (F : Finset W) (p : Strategy α) :
    ∃ b : X → α, Reads F b ∧ ∀ x k z, Run x F p k z → b x = z := by
  let good := fun (x : X) z => ∃ k, Run x (↑F) p k z
  let b := fun x => if h : ∃ z, good x z then h.choose else d
  have works (x k z) (r : Run x F p k z) : b x = z := by
    have a : ∃ z, good x z := ⟨z,k,r⟩
    unfold b
    rw [dite_eq_left a]
    obtain ⟨l,s⟩ := a.choose_spec
    exact s.unique r
  refine ⟨b,?_,works⟩
  intro x y e
  by_cases h : ∃ z, good x z
  · obtain ⟨z,k,r⟩ := h
    exact (works x _ _ r).trans (works y _ _ (r.agree e)).symm
  have hy : ¬∃ z, good y z := by
    rintro ⟨z,k,r⟩
    exact h ⟨z,k,r.agree (fun i hi => (e i hi).symm)⟩
  simp [b,h,hy]

theorem reads_cut (d : α) (q : ℕ) (p : Strategy α) :
    ∃ F, Reads F (cut d q p) := by
  induction q generalizing p with
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨F,f⟩ := ih (after p false)
    obtain ⟨G,g⟩ := ih (after p true)
    cases h : p [] with
    | inl z => exact ⟨∅,fun x y _ => by simp [cut,h]⟩
    | inr i =>
      refine ⟨insert i (F ∪ G),fun x y e => ?_⟩
      simp only [cut,h,e i (mem_insert_self _ _)]
      cases y i
      · exact f x y fun j hj => e j (mem_insert_of_mem (mem_union_left _ hj))
      exact g x y fun j hj => e j (mem_insert_of_mem (mem_union_right _ hj))

end Strategy
end LampQueries
