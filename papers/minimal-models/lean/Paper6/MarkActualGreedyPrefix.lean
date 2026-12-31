import Paper6.MarkActualGreedyLocal

/-! # Stability of the lower passes under prefix extension and widening (§9.4) -/

noncomputable section
namespace Paper6.Greedy
open Classical Finset Filter Topology Paper5 Paper5.Reduction Paper5.Reduction.Shapes
open scoped Pointwise

variable {Γ B : Type} [Group Γ] [MulAction Γ B] [TopologicalSpace B]
  [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
  {S : Finset Γ} {D : Proper S} {hf : Paper1.IsFreeAction Γ B}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m i : ℕ}
  {P Q : Set (Mark Γ)} {b : B} {x : Γ}

theorem descendants_eq (hp : Bounded P n)
    (e : ∀ j < n, (J j).inner = (K j).inner) :
    descendants J P = descendants K P := by
  ext i v
  have eq (p) (h : p ∈ P) : branch J p.2 p.1 = branch K p.2 p.1 := by
    unfold branch
    rw [e p.2 (hp p h)]
  exact ⟨fun ⟨p,h,t⟩ => ⟨p,h,by rwa [← eq p h]⟩,fun ⟨p,h,t⟩ => ⟨p,h,by rwa [eq p h]⟩⟩

theorem descend_eq (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (b : B)
    (hp : Bounded P n) (le : m ≤ n)
    (e : ∀ j < n, (J j).inner = (K j).inner)
    (r : ∀ j < m, (J j).R = (K j).R) (f : ∀ j < m, E j = F j) :
    descend D hf J E b m P = descend D hf K F b m P := by
  induction m generalizing P with
  | zero => rfl
  | succ i ih =>
    have layer_eq : layer D hf J E i b P = layer D hf K F i b P := by
      unfold layer available fresh Paper6.sites
      rw [r i (Nat.lt_succ_self i),f i (Nat.lt_succ_self i),descendants_eq hp e]
    rw [descend,descend,layer_eq]
    exact ih (bound_add hp le _) (Nat.le_of_succ_le le)
      (fun _ lt => r _ (Nat.lt_succ_of_lt lt)) (fun _ lt => f _ (Nat.lt_succ_of_lt lt))

theorem marks_eq (D : Proper S) (hf : Paper1.IsFreeAction Γ B)
    (e : ∀ j < n, J j = K j) (f : ∀ j < n, E j = F j) :
    marks D hf J E n = marks D hf K F n := by
  funext b
  have hp : Bounded (∅ : Set (Mark Γ)) n := by simp [Bounded]
  have hi (j) (lt : j < n) : (J j).inner = (K j).inner := by rw [e _ lt]
  rw [marks,marks,descend_eq D hf b hp le_rfl hi (fun j lt => by rw [e _ lt]) f]
  exact descendants_eq (bound_descend _ _ _ _ _ hp le_rfl) hi

theorem single_eq (D : Proper S) (hf : Paper1.IsFreeAction Γ B)
    (e : ∀ j < n+1, (J j).inner = (K j).inner)
    (r : ∀ j < n, (J j).R = (K j).R) (f : ∀ j < n, E j = F j) :
    single D hf J E n = single D hf K F n := by
  funext b
  rw [single,single,descend_eq D hf b (bounded_single 1 _) (Nat.le_succ _) e r f]
  exact descendants_eq (bound_descend _ _ _ _ _ (bounded_single _ _) (Nat.le_succ _)) e

open MarkSetup

theorem marks_widen (D : Proper S) (hf : Paper1.IsFreeAction Γ B)
    (J : ℕ → Shape Γ) (E : ℕ → Set B) (n s : ℕ) :
    marks D hf (widen J n s) E n = marks D hf J E n :=
  marks_eq D hf (widen_old _ _ _) (fun _ _ => rfl)

theorem single_widen (D : Proper S) (hf : Paper1.IsFreeAction Γ B)
    (J : ℕ → Shape Γ) (E : ℕ → Set B) (n s : ℕ) :
    single D hf (widen J n s) E n = single D hf J E n := by
  apply single_eq D hf _ _ (fun _ _ => rfl)
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [widen_old _ _ _ _ lt]
    rw [widen_eq]
  intro j hj
  rw [widen_old _ _ _ _ hj]

theorem spread_widen (D : Proper S) (J : ℕ → Shape Γ) (n s : ℕ) :
    spread D (widen J n s) n = spread D J n := by
  have r : radius (widen J n s) (n+1) = radius J (n+1) := by
    apply Finset.sup_congr rfl
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hj)) with lt|rfl
    · rw [widen_old _ _ _ _ lt]
    rw [widen_eq]
  rw [spread,spread,r]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [r,widen_old _ _ _ _ (mem_range.mp hj)]

end Paper6.Greedy
