import LampQueries.Protocol
import LampQueries.Decision

/-! # §4. Normalize repeated queries and truncate at arbitrary depth -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Strategy

variable {α : Type}

def patch (F : Finset W) (y x : X) (i : W) := if i ∈ F then x i else y i

theorem smaller (F : Finset W) (i : W) (hi : i ∈ F) (x y : X) :
    patch F y x = patch (F.erase i) (Function.update y i (x i)) x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [patch,hi]
  simp [patch,h]

theorem normalize (d : α) (q : ℕ) (p : Strategy α) (F : Finset W) (y : X) :
    ∃ v, Tree q F (fun x => cut d q p (patch F y x)) v := by
  induction q generalizing p F y with
  | zero => exact ⟨_,Tree.leaf _ _ (cut d 0 p y)⟩
  | succ q ih =>
    cases h : p [] with
    | inl z =>
      simp only [cut,h]
      exact ⟨_,Tree.leaf _ _ z⟩
    | inr i =>
      simp only [cut,h]
      by_cases m : i ∈ F
      · obtain ⟨v,f⟩ := ih (after p false) (F.erase i) (Function.update y i false)
        obtain ⟨w,g⟩ := ih (after p true) (F.erase i) (Function.update y i true)
        have eq : (fun x => cut d q (after p (patch F y x i)) (patch F y x)) =
            branch i
              (fun x => cut d q (after p false) (patch (F.erase i) (Function.update y i false) x))
              (fun x => cut d q (after p true) (patch (F.erase i) (Function.update y i true) x)) := by
          funext x
          have a : patch F y x i = x i := by simp [patch,m]
          rw [a,smaller F i m,branch]
          cases x i <;> simp
        rw [eq]
        exact ⟨_,Tree.ask m f g⟩
      have e (x) : patch F y x i = y i := by simp [patch,m]
      simp_rw [e]
      obtain ⟨v,t⟩ := ih (after p (y i)) F y
      exact ⟨v,t.extend⟩

theorem cut_tree (d : α) (q : ℕ) (p : Strategy α) :
    ∃ F v, Tree q F (cut d q p) v := by
  obtain ⟨F,h⟩ := reads_cut d q p
  let y : X := fun _ => false
  obtain ⟨v,t⟩ := normalize d q p F y
  have e : (fun x => cut d q p (patch F y x)) = cut d q p :=
    funext fun x => h _ x fun i hi => by simp [patch,hi]
  rw [e] at t
  exact ⟨F,v,t⟩

end LampQueries.Strategy
