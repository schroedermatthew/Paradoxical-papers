import Paper6.MarkAppend

/-! # The inductive step for the marking data, §§6.1–6.3 -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {S : Finset Γ} {D : Proper S} {J : ℕ → Shape Γ}
  {E : ℕ → Set B} {n Δ h : ℕ} {η : ℝ} {R : Readings Γ B W}

/-- Numerical and geometric data kept at each finite stage. -/
structure MarkData (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B) (Δ n : ℕ) : Prop where
  geo : Geometry D J n
  budget : Budgets J Δ n
  lists : ListData D J E n
  clopen : ∀ i < n, IsClopen (E i)
  ne : ∀ i < n, (E i).Nonempty
  loss_eq : ∀ i < n, (J i).δ = (1/2 : ℝ)^(i+3)
  ball : ∀ i < n, ∀ v, D.d 1 v ≤ i+1 → v ∈ (J i).B

omit [ContinuousConstSMul Γ B] [TopologicalSpace B] in
theorem mark_zero_lists (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B) :
    ListData D J E 0 := by
  constructor <;> simp

omit [ContinuousConstSMul Γ B] in
theorem mark_zero (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B) (Δ : ℕ) :
    MarkData D J E Δ 0 := by
  exact ⟨by constructor <;> simp,by constructor <;> simp,
    mark_zero_lists D J E,by simp,by simp,by simp,by simp⟩

/-- The next scale at the chosen witness. C is the finite incident
test of (E2). Its event includes the witness, and in particular forces
equality of multiplicities at the shape. -/
theorem mark_step (old : MarkData D J E Δ n)
    (G : B → EdgeCounts D) (hd : ∀ b, (G b).Bounded Δ) (he : ∀ b, (G b).Expands η)
    (hη : 6 < η) (hh : (Δ : ℝ) - η + 2 ≤ 2*h)
    (C : B → Finset Γ → Set B) (cc : ∀ b A, IsClopen (C b A))
    (cm : ∀ b A, b ∈ C b A)
    (agree : ∀ b A, ∀ z ∈ C b A, ∀ v, ∀ x ∈ A, (G z).mult v x = (G b).mult v x)
    {Y : Set W} (ne : Y.Nonempty)
    (valid : ∀ w ∈ Y, (∀ i < n, R.mark w i ⊆ sites Γ E (R.base w) i) ∧
      Nested J (R.mark w) n ∧ Separated D J (R.mark w) n ∧
      Covers D J (R.mark w) (sites Γ E (R.base w)) n)
    (target : W → Probe Γ → Γ) (lower : ℕ → ℕ) (T : Test Γ B) :
    let U := Test.chosen R T n Y
    ∃ (K : ℕ → Shape Γ) (F : ℕ → Set B) (w : W), w ∈ Y ∧
      (∀ i < n, K i = J i) ∧ (∀ i < n, F i = E i) ∧
      MarkData D K F Δ (n+1) ∧ Witness R K U n w ∧
      lower (K n).L ≤ (K n).R ∧ (∀ p ∈ U.2, target w p.1 ∈ (K n).B) ∧
      R.base w ∈ F n ∧ F n ⊆ C (R.base w) (K n).B ∩ (U.1 : Set B) ∧
      (G (R.base w)).Good (η-2) (K n).B ∧ ∀ b ∈ F n, Incident (G b) (K n).B h := by
  let U := Test.chosen R T n Y
  obtain ⟨ready,w,meets,hw⟩ := Test.choose_witness R T n ne
  obtain ⟨adm,nest,sep,cov⟩ := valid w hw
  obtain ⟨N,nb,ns,nt⟩ := Test.seed D U n (target w)
  obtain ⟨A,L,one,sub,good,ok,mem,sel,covers⟩ :=
    shape15 (hd _) (he (R.base w)) hη old.geo old.budget sep nest cov old.loss_eq N
  obtain ⟨V,cv,bv,inc,child,_,lc⟩ := admissible_neighborhood old.clopen
    ((cc (R.base w) A).inter U.1.isClopen) ⟨cm _ _,meets.1⟩ ok
    (fun g i e => adm i (ok _ _ e).1 (mem g i e)) covers
  obtain ⟨K,e,hr,hb,a,l,δ,bound,_⟩ := append_shape old.geo old.budget one ok lower
  let F := Function.update E n V
  have f (i) (hi : i < n) : F i = E i := Function.update_of_ne hi.ne _ _
  have fn : F n = V := Function.update_self _ _ _
  refine ⟨K,F,w,hw,e,f,?_,?_,bound,?_,?_,?_,?_,?_⟩
  · refine ⟨hr,hb,?_,?_,?_,?_,?_⟩
    · apply old.lists.extend old.geo e f _ _ _ sep
      · rwa [l]
      · rwa [a,l]
      · rwa [fn,a,l]
      · rwa [fn,l]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [f i lt]
        exact old.clopen _ lt
      rwa [fn]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [f i lt]
        exact old.ne _ lt
      exact ⟨_,fn.symm ▸ bv⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [e i lt]
        exact old.loss_eq _ lt
      exact δ
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [e i lt]
        exact old.ball _ lt
      rw [a]
      exact fun v hv => sub (nb v hv)
  · exact ⟨ready,meets,by rw [a]; exact ns.trans sub,by rw [l]; exact mem,
      by rw [l]; exact fun i hi v hv => sel i hi v (ns hv)⟩
  · rw [a]
    exact fun p hp => sub (nt p hp)
  · rwa [fn]
  · rw [fn,a]
    exact inc
  · rwa [a]
  · rw [fn,a]
    intro b bV
    exact incident_transfer (fun _ => witness_bound (hd _) good hh)
      (agree _ _ _ (inc bV).1)

end Paper6
