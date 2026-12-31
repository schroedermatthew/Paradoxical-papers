import Paper5.GroveLeading
import Paper5.GroveReduce

/-! # Translation-compatible cutoffs on edge monomials -/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset TopologicalSpace
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L
local notation "E" => Edge Γ L
local notation "Z" => F.Stopped

variable [ContinuousConstSMul Γ X] {n : ℕ}

theorem part_move (Q : F.Mask n) (g : Γ) (T : Finset E) (a : C(X,ℤ)) :
    F.part Q (move g⁻¹ T) (pull g a) = pull g (F.part Q T a) := by
  change F.mono _ (charFn _ * pull g a) = pull g (F.mono T (charFn _ * a))
  rw [F.pull_mono]
  congr 1
  ext x
  simp only [mul_apply,pull_apply,charFn_apply]
  have b : x ∈ Q.onSet (move g⁻¹ T) ↔ g • x ∈ Q.onSet T := by
    simpa only [inv_smul_smul] using Q.stable g⁻¹ T (g • x)
  rw [if_congr b rfl rfl]

omit [ContinuousConstSMul Γ X] in
theorem part_sum (Q : F.Mask n) (T : Finset E) (a : C(X,ℤ)) {U : Finset (Finset E)}
    (ht : T ∈ U) :
    ∑ R ∈ U, F.part Q R (if T = R then a else 0) = F.part Q T a := by
  rw [sum_eq_single_of_mem T ht]
  · rw [ite_eq_left rfl]
  exact fun _ _ ne => by rw [ite_eq_right (Ne.symm ne),map_zero]

variable [CompactSpace X] [TotallySeparatedSpace X]

omit [ContinuousConstSMul Γ X] in
theorem part_rest (Q : F.Mask n) {T : Finset E} (ht : T.card ≤ n+1) (a : C(X,ℤ)) :
    F.mono T a - F.part Q T a ∈ F.deg n := by
  have eq : F.mono T a - F.part Q T a = F.mono T (a - charFn (Q.onSet T) * a) := by
    change F.mono _ _ - F.mono _ _ = _
    ext z
    simp only [sub_apply,F.mono_apply,sub_mul]
  rw [eq]
  by_cases e : T.card ≤ n
  · exact F.mono_mem _ e _
  apply F.deg_mono (show T.card - 1 ≤ n by omega)
  apply F.lower_mono
  intro x ha hb
  simp [charFn_apply,Q.full T (by omega) x ⟨ha,hb⟩]

theorem generator (g : Γ) {S : Finset E} (hs : S.card ≤ n+1) (a : C(X,ℤ)) :
    F.Leading n (F.mono S a - pull g (F.mono S a)) := by
  let T := move g⁻¹ S
  have ht : T.card ≤ n+1 := (move_card _ _).trans_le hs
  refine ⟨{S,T},fun R => (if S = R then a else 0) - (if T = R then pull g a else 0),?_,?_,?_⟩
  · intro R hr
    simp only [mem_insert,mem_singleton,not_or] at hr
    simp only [ite_eq_right (Ne.symm hr.1),ite_eq_right (Ne.symm hr.2),sub_zero]
  · intro R hr x δ d
    rw [F.pull_mono,map_sub,d S (hr.symm ▸ hs),d T (hr.symm ▸ ht)]
    dsimp only
    split <;> split <;> simp
  intro Q U hU
  have h₁ : S ∈ U := hU (mem_insert_self _ _)
  have h₂ : T ∈ U := hU (by simp)
  simp only [map_sub,sum_sub_distrib,F.part_sum Q S a h₁,F.part_sum Q T (pull g a) h₂]
  rw [show T = move g⁻¹ S from rfl,F.part_move]
  rw [sub_sub_sub_comm]
  exact Forest.difference g (F.part_rest Q hs a)

theorem leading_step (g : Γ) {f : C(Z,ℤ)} (h : f ∈ F.deg (n+1)) :
    F.Leading n (f - pull g f) := by
  induction h using AddSubgroup.closure_induction with
  | mem f h =>
    obtain ⟨S,hs,a,rfl⟩ := h
    exact F.generator g hs a
  | zero =>
    rw [show pull g (0 : C(Z,ℤ)) = 0 from rfl,sub_zero]
    exact Leading.zero F n
  | add f u _ _ i j =>
    rw [show pull g (f+u) = pull g f + pull g u from rfl,add_sub_add_comm]
    exact i.add j
  | neg f _ i =>
    rw [show pull g (-f) = -pull g f from rfl,neg_sub_neg,← neg_sub]
    exact i.neg

theorem leading {f : C(Z,ℤ)} (h : f ∈ F.lower (n+1)) : F.Leading n f := by
  induction h using AddSubgroup.closure_induction with
  | mem f h =>
    obtain ⟨g,y,hy,rfl⟩ := h
    exact F.leading_step g hy
  | zero => exact Leading.zero F n
  | add _ _ _ _ i j => exact i.add j
  | neg _ _ i => exact i.neg

end Paper5.Grove.Family
