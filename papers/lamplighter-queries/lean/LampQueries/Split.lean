import LampQueries.Coefficients
import LampQueries.Tree

/-! # §4. A coefficient with the root bit absent is a branch average -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries.Walsh

variable {q : ℕ} {F D : Finset W} {i : W} {f g : X → ℂ} {d e : W → ℝ}

theorem int_χ (loc : Reads F f) (D : Finset W) :
    Integrable (fun x => f x * χ D x) ν := by
  obtain ⟨b,rfl⟩ := expand loc
  unfold poly
  simp_rw [sum_mul,mul_assoc]
  exact integrable_finsetSum _ fun _ _ => int_term _ _ _

theorem untouched (a : Reads (F.erase i) f) (b : Reads (F.erase i) g) (miss : i ∉ D) :
    coeff (branch i f g) D = (coeff f D + coeff g D)/2 := by
  have no : ¬ insert i D ⊆ F.erase i := fun h => notMem_erase _ _ (h (mem_insert_self _ _))
  have eq (x : X) : branch i f g x * χ D x =
      (f x*χ D x + g x*χ D x + (f x*χ (insert i D) x - g x*χ (insert i D) x))/2 := by
    rw [show χ (insert i D) x = bit (x i) * χ D x from prod_insert miss]
    unfold branch bit
    cases x i <;> simp
    ring
  unfold coeff
  simp_rw [eq]
  have j : Integrable (fun x => f x*χ D x + g x*χ D x) ν := (int_χ a D).add (int_χ b D)
  have k : Integrable (fun x => f x*χ (insert i D) x - g x*χ (insert i D) x) ν :=
    (int_χ a _).sub (int_χ b _)
  rw [integral_div,integral_add j k,integral_add (int_χ a D) (int_χ b D),
    integral_sub (int_χ a (insert i D)) (int_χ b (insert i D))]
  have h := absent a no
  have k' := absent b no
  unfold coeff at h k'
  rw [h,k',sub_zero,add_zero]

theorem touched (a : Reads (F.erase i) f) (b : Reads (F.erase i) g) (mem : i ∈ D) :
    coeff (branch i f g) D = (coeff f (D.erase i) - coeff g (D.erase i))/2 := by
  have flip : Reads (F.erase i) (fun x => -g x) :=
    fun x y h => congrArg Neg.neg (b x y h)
  have eq : coeff (branch i f g) D =
      coeff (branch i f (fun x => -g x)) (D.erase i) := by
    unfold coeff
    congr 1
    funext x
    rw [show χ D x = bit (x i) * χ (D.erase i) x from (mul_prod_erase _ _ mem).symm]
    unfold branch bit
    cases x i <;> simp
  rw [eq,untouched a flip (notMem_erase _ _)]
  simp only [coeff,neg_mul,integral_neg,sub_eq_add_neg]

theorem degree (tree : Tree q F f d) : ∀ D : Finset W, q < D.card → coeff f D = 0 := by
  induction tree with
  | leaf q F z =>
    intro D h
    have ne : ¬D ⊆ ∅ := fun p => by have := card_le_card p; rw [card_empty] at this; omega
    exact absent (F := ∅) (fun _ _ _ => rfl) ne
  | @ask q F i f g d e m a b l r =>
    intro D h
    by_cases p : i ∈ D
    · have c : q < (D.erase i).card := by rw [card_erase_of_mem p]; omega
      rw [touched a.localize b.localize p,l _ c,r _ c,sub_self,zero_div]
    rw [untouched a.localize b.localize p,l _ (by omega),r _ (by omega),add_zero,zero_div]

end LampQueries.Walsh
