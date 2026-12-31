import Paper5.OpenPiece

/-! # Comparison and the geometric hypothesis of Theorem A -/

noncomputable section
open Classical
namespace Paper5

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X]

/-- Recover two actual clopen sets from the comparison of the two stacks. -/
theorem Fits.twoCopies (h : Fits Γ X 2 1) : TwoCopies Γ X := by
  obtain ⟨J,_,row,s,P,e,hp⟩ := h.packing
  let A (a : Fin 2) := ⋃ i : {j // row j = a}, P i.val
  have ha (a) : IsClopen (A a) := isClopen_iUnion_of_finite fun i => hp i.val
  have t (a) : Tagged Γ Set.univ (A a) 1 1 := by
    apply Moves.tagged
    apply Moves.symm
    refine ⟨{j // row j = a},inferInstance,fun i => P i.val,fun i => s i.val,fun i => hp _,?_,?_⟩
    · intro x
      refine count_split _ _ _ (fun i hi => Set.mem_iUnion.mpr ⟨i,hi⟩) ?_
      intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i,hi,fun j hj => Subtype.ext (e.disjoint _ _ _ hj hi)⟩
    · intro y
      refine count_split _ _ _ (fun _ _ => trivial) ?_
      intro _
      obtain ⟨i,⟨hi,hy⟩,hu⟩ := e.target a y trivial
      refine ⟨⟨i,hi⟩,⟨_,hy,smul_inv_smul _ _⟩,?_⟩
      rintro j ⟨x,hx,rfl⟩
      exact Subtype.ext (hu _ ⟨j.property, by simpa using hx⟩)
  refine ⟨A 0,A 1,ha _,ha _,?_,t _,t _⟩
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  exact zero_ne_one (i.property.symm.trans ((congrArg row (e.disjoint x _ _ hi hj)).trans j.property))

variable [CompactSpace X]

theorem comparison_of_positive (hc : Comparison Γ X)
    {f : C(X, ℤ)} (hf : f ∈ differences Γ X) (hp : ∀ x, 1 ≤ f x) :
    TwoCopies Γ X :=
  (hc.of_positive hf hp).twoCopies

/-- Equation (1). Under comparison, a finite period itself supplies
the positive function. The infinite case needs only divisibility. -/
theorem comparison_iff (hc : Comparison Γ X) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Equidecomp Γ X i j ↔ (period Γ X : ℤ) ∣ (j : ℤ) - i := by
  by_cases hp : period Γ X = 0
  · rw [infinite_iff_equal hp]
    simp [hp,sub_eq_zero,eq_comm]
  exact (hc.of_positive (period_mem Γ X) (by
    intro x
    simpa using Nat.pos_of_ne_zero hp)).classify hi hj

end Paper5
