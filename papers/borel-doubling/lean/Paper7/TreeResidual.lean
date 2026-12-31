import Mathlib.Topology.Baire.LocallyCompactRegular
import Paper7.TreeRegular

/-! # Paper 7, §13.3. Excluding countably many closed returns -/

open Set Function Classical SimpleGraph Paper2.Rooted Paper2.Marks
open Paper7.Arrays.Example (Γ)
open Paper7.Threshold Paper7.TreeGame
namespace Paper7.Comeager
variable {n : ℕ}

theorem closed_live (w : List (Palette n)) :
    IsClosed {x : X n | Live turn x w} := by
  induction w with
  | nil => simp [Live]
  | cons i w ih =>
    have h : IsClosed {x : X n | turn i x ≠ x} := by
      simp only [active]
      exact (isClosed_discrete {s : Star n | s.has i}).preimage local_star.continuous
    exact ih.inter (h.preimage (continuous_walk continuous_turn w))

theorem open_no_return (w : List (Palette n)) :
    IsOpen {x : X n | ¬ (Path turn x w ∧ w.foldr turn x = x)} := by
  have chain : IsClosed {_x : X n | w.IsChain (· ≠ ·)} := by
    by_cases h : w.IsChain (· ≠ ·) <;> simp [h]
  exact (((closed_live w).inter chain).inter
    (isClosed_eq (continuous_walk continuous_turn w) continuous_id)).isOpen_compl

theorem intersection_rigid (n : ℕ) :
    rigidTrees n = ⋂ g : Γ n, ⋂ w : {w : List (Palette n) // w ≠ []},
      (fun x : X n => g • x) ⁻¹' {y | ¬ (Path turn y w.val ∧ w.val.foldr turn y = y)} := by
  ext x
  simp only [rigidTrees,mem_ofPred_eq,mem_iInter,mem_preimage]
  constructor
  · rintro h g w ⟨a,b⟩
    exact h g ⟨w.val,[],a,⟨trivial,by simp⟩,w.property,b⟩
  · intro h g bad
    obtain ⟨w,ne,hw,e⟩ := bad.loop invol
    exact h g ⟨w,ne⟩ ⟨hw,e⟩

theorem rigid_large_of_dense
    (perturb : ∀ w : List (Palette n), w ≠ [] →
      Dense {x : X n | ¬ (Path turn x w ∧ w.foldr turn x = x)}) :
    IsGδ (rigidTrees n) ∧ Dense (rigidTrees n) ∧ IsMeagre (rigidTrees n)ᶜ := by
  let := Arrays.Example.countable n
  rw [intersection_rigid]
  let U := fun (g : Γ n) (w : {w : List (Palette n) // w ≠ []}) =>
    (fun x : X n => g • x) ⁻¹' {y | ¬ (Path turn y w.val ∧ w.val.foldr turn y = y)}
  have op (g w) : IsOpen (U g w) := (open_no_return w.val).preimage (continuous_const_smul g)
  have den (g w) : Dense (U g w) := (perturb _ w.property).preimage (isOpenMap_smul g)
  have gd (g) := IsGδ.iInter fun w => (op g w).isGδ
  have h := dense_iInter_of_Gδ gd fun g => dense_iInter_of_isOpen (op g) (den g)
  exact ⟨IsGδ.iInter gd,h,by rw [IsMeagre,compl_compl]; exact residual_of_dense_Gδ (IsGδ.iInter gd) h⟩

end Paper7.Comeager
