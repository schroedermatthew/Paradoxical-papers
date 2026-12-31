import Paper6.MarkActualGreedyPrefix

/-! # The full passes and the passes below one forced center (§9) -/

noncomputable section
namespace Paper6.Greedy
open Classical Finset Filter Topology Paper5 Paper5.Reduction Paper5.Reduction.Shapes
open scoped Pointwise

variable {Γ B : Type} [Group Γ] [MulAction Γ B] [TopologicalSpace B]
  [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
  {S : Finset Γ} {D : Proper S} {hf : Paper1.IsFreeAction Γ B}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m i : ℕ}
  {P Q : Set (Mark Γ)} {b : B} {x : Γ}

/-- Clopen tests on the base suffice for the lower passes. The set of
larger marks can also be a constant singleton, with no equivariance. -/
theorem descend_clopen (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (he : ∀ j < n, IsClopen (E j)) {A : B → Set (Mark Γ)}
    (hp : ∀ b, Bounded (A b) n) (cp : ∀ p, IsClopen {b | p ∈ A b})
    (le : m ≤ n) (p : Mark Γ) : IsClopen {b | p ∈ descend D hf J E b m (A b)} := by
  induction m generalizing A with
  | zero => exact cp p
  | succ i ih =>
    apply ih (A := fun b => add (A b) i (layer D hf J E i b (A b)))
      (fun b => bound_add (hp b) le _) _ (Nat.le_of_succ_le le)
    intro a
    have ca (x : Γ) : IsClopen {b | x ∈ available D J E i b (A b)} :=
      (site_test (he i le) x).inter (fresh_test hr hp cp i x)
    have c : IsClopen {b | a.1 ∈ layer D hf J E i b (A b)} :=
      Coloring.greedy_clopen (color_exists D hf (J i).R).choose_spec.1 ca a.1
    by_cases e : a.2 = i
    · simpa [add,e,Set.ofPred_or] using (cp a).union c
    simpa [add,e] using cp a

theorem marks_clopen (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (he : ∀ j < n, IsClopen (E j)) (i : ℕ) (v : Γ) :
    IsClopen {b | v ∈ marks D hf J E n b i} :=
  descendants_clopen hr (P := fun b => descend D hf J E b n ∅)
    (fun b => bound_descend D hf J E b (by simp [Bounded]) le_rfl)
    (descend_clopen hf hr he (A := fun _ => ∅) (by simp [Bounded]) (by simp; exact isClopen_empty) le_rfl) i v

theorem single_clopen (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (he : ∀ j < n+1, IsClopen (E j)) (i : ℕ) (v : Γ) :
    IsClopen {b | v ∈ single D hf J E n b i} := by
  have cp (p : Mark Γ) : IsClopen {_b : B | p ∈ ({(1,n)} : Set (Mark Γ))} := by
    by_cases h : p = (1,n)
    · simpa [h] using (isClopen_univ : IsClopen (Set.univ : Set B))
    simpa [h] using (isClopen_empty : IsClopen (∅ : Set B))
  exact descendants_clopen hr (P := fun b => descend D hf J E b n {(1,n)})
    (fun b => bound_descend D hf J E b (bounded_single _ _) (Nat.le_succ _))
    (descend_clopen hf hr he (A := fun _ => {(1,n)}) (fun _ => bounded_single _ _)
      cp (Nat.le_succ _)) i v

theorem finish (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (hl : ListData D J E n) (le : m ≤ n)
    (hp : Paper6.Centers D J E b P n m) :
    Paper6.Centers D J E b (descend D hf J E b m P) n 0 := by
  induction m generalizing P with
  | zero => exact hp
  | succ i ih =>
    exact ih (Nat.le_of_succ_le le)
      (hp.add hr hl le (pick_sub D hf _ _ _) (pick_sep D hf _ _ _) (pick_cover D hf _ _ _))

theorem marks_valid (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (hl : ListData D J E n) (b : B) :
    let M := marks D hf J E n b
    (∀ i < n, M i ⊆ Paper6.sites Γ E b i) ∧ Nested J M n ∧
      Separated D J M n ∧ Covers D J M (Paper6.sites Γ E b) n := by
  have hp : Paper6.Centers D J E b ∅ n n :=
    ⟨by simp,by simp,fun i hi lt => (lt.not_ge hi).elim⟩
  exact (finish hf hr hl le_rfl hp).complete hr hl

theorem run_empty (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (h : Bounded P n) (le : m ≤ n) (E : ℕ → Set B) (b : B) (i : ℕ) (hi : n ≤ i) :
    run D hf J E m b P i = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro v ⟨p,hp,e⟩
  have lt := bound_descend D hf J E b h le p hp
  exact hi.not_gt ((hr.branch lt e).1.trans_lt lt)

theorem marks_empty (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (E : ℕ → Set B) (b : B) (i : ℕ) (hi : n ≤ i) :
    marks D hf J E n b i = ∅ :=
  run_empty hf hr (by simp [Bounded]) le_rfl E b i hi

theorem single_empty (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) (b : B) (i : ℕ) (hi : n+1 ≤ i) :
    single D hf J E n b i = ∅ :=
  run_empty hf hr (bounded_single _ _) (Nat.le_succ _) E b i hi

omit [TopologicalSpace B] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
    [ContinuousConstSMul Γ B] in
theorem restrict_last (hr : Geometry D J (n+1)) (hl : ListData D J E (n+1))
    (f : ∀ i < n, F i = E i) (sub : F n ⊆ E n) : ListData D J F (n+1) := by
  have inc (j) (hj : j < n+1) : F j ⊆ E j := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [f j h]
    exact sub
  constructor
  · exact fun j hj b hb => (hl.cov j hj b (inc j hj hb)).transfer
      (fun _ _ => rfl) f (Nat.le_of_lt_succ hj)
  · intro j hj b hb v i hi
    unfold Paper6.sites
    rw [f i ((hr.inner _ hj _ _ hi).1.trans_le (Nat.le_of_lt_succ hj))]
    exact hl.child _ hj b (inc j hj hb) v i hi
  exact hl.witness

/-- The forced center gives a legal single insertion. To reuse the
coverage induction, temporarily restrict top admissibility to the
current base point. Freeness makes 1 its only admissible site. The
lower passes make no test on that top admissibility set. -/
theorem single_valid (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (hl : ListData D J E (n+1)) (hb : b ∈ E n) :
    let N := single D hf J E n b
    (∀ i < n+1, N i ⊆ Paper6.sites Γ E b i) ∧ Nested J N (n+1) ∧
      Separated D J N (n+1) ∧ Covers D J N (Paper6.sites Γ E b) n := by
  let F := Function.update E n {b}
  have f (i : ℕ) (hi : i < n) : F i = E i := Function.update_of_ne hi.ne _ _
  have fn : F n = {b} := Function.update_self _ _ _
  have sub : F n ⊆ E n := by rw [fn]; exact Set.singleton_subset_iff.mpr hb
  have ls := restrict_last hr hl f sub
  have hp : Paper6.Centers D J F b {(1,n)} (n+1) n := by
    constructor
    · rintro p rfl
      exact ⟨le_rfl,Nat.lt_succ_self _,by simp [Paper6.sites,fn]⟩
    · rintro _ rfl _ rfl ne
      exact (ne rfl).elim
    · intro j lo hi v hv
      obtain rfl := Nat.le_antisymm lo (Nat.le_of_lt_succ hi)
      change v⁻¹ • b ∈ F _ at hv
      rw [fn,Set.mem_singleton_iff] at hv
      have e := inv_eq_one.mp (hf _ _ hv)
      exact ⟨1,member_desc (Set.mem_singleton _),by rw [e,D.self]; omega⟩
  have fin := (finish hf hr ls (Nat.le_succ _) hp).complete hr ls
  dsimp only
  simp only [show single D hf J E n = single D hf J F n from
    (single_eq D hf (fun _ _ => rfl) (fun _ _ => rfl) f).symm]
  refine ⟨?_,fin.2.1,fin.2.2.1,?_⟩
  · intro i hi v hv
    have a := fin.1 i hi hv
    change v⁻¹ • b ∈ F i at a
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [f _ lt] at a
      exact a
    exact sub a
  intro i hi v hv
  apply fin.2.2.2 i (Nat.lt_succ_of_lt hi) v
  unfold Paper6.sites
  rw [f i hi]
  exact hv

end Paper6.Greedy
