import Paper5.TwoForestsPacking

/-! # Nonnegative heights indexed by a symmetric set in §2.4 -/

noncomputable section
namespace Paper6.Base
open Set TopologicalSpace Paper5
open scoped Pointwise
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

/-- The clopen levels defining the labelled summands of (2). -/
theorem levels (h : ¬HasInvariantProbability H X) :
    ∃ (I : Type) (_ : Fintype I) (s : I → H) (b : I → C(X,ℤ)),
      (∀ i x, b i x = 0 ∨ b i x = 1) ∧
      ∀ x, 1 ≤ ∑ i, (b i x - b i (s i • x)) := by
  classical
  obtain ⟨a,ha,hp⟩ := positive_of_no_probability h
  obtain ⟨p,q,_,_,⟨J,_,U,g,hu,hs,ht⟩,he⟩ := moves_of_mem ha
  let b : J → C(X,ℤ) := fun i => ⟨fun x => (stack (U i) 1 x : ℤ),
    ((stack_lc (hu i) 1).comp (fun n => (n : ℤ))).continuous⟩
  refine ⟨J,inferInstance,fun i => (g i)⁻¹,b,fun i x => ?_,fun x => ?_⟩
  · simp only [b,ContinuousMap.coe_mk,stack]
    split <;> simp
  have e (i : J) : b i ((g i)⁻¹ • x) = (stack (motion (g i) '' U i) 1 x : ℤ) := by
    have eq : x ∈ motion (g i) '' U i ↔ (g i)⁻¹ • x ∈ U i := by
      constructor
      · rintro ⟨z,hz,hzx⟩
        rw [← hzx,motion_apply,inv_smul_smul]
        exact hz
      · intro hx
        exact ⟨_,hx,smul_inv_smul _ _⟩
    simp [b,stack,eq]
  rw [Finset.sum_sub_distrib]
  simp only [e]
  change 1 ≤ (∑ i, (stack (U i) 1 x : ℤ)) - ∑ i, (stack (motion (g i) '' U i) 1 x : ℤ)
  rw [← Nat.cast_sum,← Nat.cast_sum,hs,ht,he]
  exact hp x

/-- (2). Include the specified steps of T, drop the identity, and combine
all levels with the same displacement. T may include the steps of §2.3. -/
theorem equation2 (h : ¬HasInvariantProbability H X) (T : Finset H)
    (gen : Subgroup.closure (T : Set H) = ⊤) :
    ∃ (S : Finset H) (M : ℕ) (a : H → C(X,ℤ)),
      (1 : H) ∉ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ (∀ g ∈ T, g ≠ 1 → g ∈ S) ∧
      Subgroup.closure (S : Set H) = ⊤ ∧ 1 ≤ M ∧
      (∀ g x, 0 ≤ a g x ∧ a g x ≤ M) ∧
      ∀ x, 1 ≤ ∑ g ∈ S, (a g x - a g (g • x)) := by
  classical
  obtain ⟨I,_,s,b,hb,hp⟩ := levels h
  let F := T ∪ Finset.univ.image s
  let S := (F ∪ F⁻¹).erase 1
  have incl (g) (hg : g ∈ F) (hne : g ≠ 1) : g ∈ S :=
    Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _ hg⟩
  let a : H → C(X,ℤ) := fun g => ∑ i, if s i = g then b i else 0
  refine ⟨S,Fintype.card I + 1,a,Finset.notMem_erase _ _,?_,
    fun g hg => incl g (Finset.mem_union_left _ hg),?_,by omega,?_,?_⟩
  · intro g hg
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hg
    refine Finset.mem_erase.mpr ⟨inv_ne_one.mpr h₁,?_⟩
    simpa [Finset.mem_union,or_comm] using h₂
  · apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    by_cases e : g = 1
    · rw [e]; exact Subgroup.one_mem _
    exact Subgroup.subset_closure (incl _ (Finset.mem_union_left _ hg) e)
  · intro g x
    have bounds (i) : 0 ≤ (if s i = g then b i else 0) x ∧
        (if s i = g then b i else 0) x ≤ 1 := by
      split
      · rcases hb i x with e|e <;> simp [e]
      · simp
    unfold a
    rw [sum_apply]
    exact ⟨Finset.sum_nonneg (fun i _ => (bounds i).1),
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (bounds i).2)).trans (by simp)⟩
  · intro x
    apply (hp x).trans_eq
    simp only [a,sum_apply,← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : s i = 1
    · have hn (g : H) (hg : g ∈ S) : s i ≠ g :=
        fun eq => (Finset.mem_erase.mp hg).1 (eq.symm.trans e)
      rw [Finset.sum_eq_zero (fun g hg => by simp [hn g hg])]
      simp [e]
    have hs := incl (s i) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))) e
    rw [Finset.sum_eq_single_of_mem (s i) hs]
    · simp
    · intro g _ ne
      simp [Ne.symm ne]

end Paper6.Base
