import Paper6.RepairModels

/-! # The common path bound of (M4), §§9.3–9.4 -/

namespace Paper6.Repair.Data
open Paper1 Paper5 TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
  (a : Data Γ B) (hf : IsFreeAction Γ B)
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → a.rules.space} {n : ℕ}

/-- §9.4. One common bound including all untouched higher rows. -/
theorem common_bound (st : a.Stage hf J E w n) :
    ∃ p, (n = 0 → p = 2) ∧ ∀ k, ∀ d : ℕ+, d.val ∣ k+1 → ∃ f : a.map d, a.Equiv d f ∧
      a.Sol J w (a.old hf J E n) n k d f ∧ a.Paths J (a.old hf J E n) n k d f p ∧
      (n ≤ k → f = a.start k d) := by
  let Q := fun k d p => ∃ f : a.map d, a.Equiv d f ∧ a.Sol J w (a.old hf J E n) n k d f ∧
      a.Paths J (a.old hf J E n) n k d f p
  have active : ∃ p, (n = 0 → p = 0) ∧ ∀ k < n, ∀ d : ℕ+, d.val ∣ k+1 → Q k d p := by
    by_cases zero : n = 0
    · exact ⟨0,fun _ => rfl,fun k hk => (Nat.not_lt_zero k (zero ▸ hk)).elim⟩
    suffices ∃ p, ∀ k < n, ∀ d : ℕ+, d.val ∣ k+1 → Q k d p by
      obtain ⟨p,h⟩ := this
      exact ⟨p,fun e => (zero e).elim,h⟩
    apply thresholds
    intro k hk d hd
    obtain ⟨f,p,ef,s,hp⟩ := st k hk d hd
    refine ⟨p,fun t ht => ⟨f,ef,s,?_⟩⟩
    intro z x hx y hy e
    exact (hp z x hx y hy e).mono ht
  obtain ⟨p,zero,hp⟩ := active
  refine ⟨max p (size J n + 1),?_,?_⟩
  · intro e
    simp [zero e,e,size]
  intro k d hd
  by_cases hk : k < n
  · obtain ⟨f,ef,s,path⟩ := hp k hk d hd
    refine ⟨f,ef,s,?_,fun h => (h.not_gt hk).elim⟩
    intro z x hx y hy e
    exact (path z x hx y hy e).mono (le_max_left _ _)
  refine ⟨_,a.start_eq k d,fun z => ?_,fun z => ?_,fun _ => rfl⟩
  · obtain ⟨ok,div,_⟩ := a.start_good k d hd z 0
    exact ⟨ok,a.start_loops k d z,div,fun i h hi => (hk (lt_of_le_of_lt h hi)).elim⟩
  have empty : protectedAt J (a.old hf J E n z.1) k n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro v ⟨i,h,hi,_⟩
    omega
  rw [empty]
  intro x hx y hy e
  exact ((a.start_good k d hd z (size J n)).2.2 x hx y hy e).mono (le_max_right _ _)

end Paper6.Repair.Data
