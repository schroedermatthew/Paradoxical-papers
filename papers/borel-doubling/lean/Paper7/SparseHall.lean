import Paper7.SparseBase
import Paper7.ForestHall

/-! # Paper 7 §13.3. Removing one matched pair

Apply Hall on the residual set, using symmetry for the second direction.
A bijection supported by edges exchanges sides. Using that bijection on
one side and its inverse on the other yields an involutive matching.
Removing any one matched pair leaves the matching on the remaining set.
No regularity of this auxiliary matching is used.
-/

noncomputable section
open Classical Function Set

namespace Paper7.Sparse.Chart
variable {I W : Type} [Fintype I] [TopologicalSpace W] (C : Chart I W) {U : Set W}

private def neighborhood (U : Set W) (A : Finset U) : Finset U :=
  (C.N U (A.image Subtype.val)).subtype (· ∈ U)

private theorem neighbors (A : Finset U) (y : U) :
    y ∈ C.neighborhood U A ↔ ∃ x ∈ A, C.edge x y := by
  rw [neighborhood,Finset.mem_subtype,C.mem_N]
  constructor
  · rintro ⟨_,x,hx,e⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨a,ha,e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨y.property,x,Finset.mem_image_of_mem _ hx,e⟩

private theorem hall_subtype (h : C.Hall U) (A : Finset U) :
    A.card ≤ (C.neighborhood U A).card := by
  have sub : ∀ x ∈ A.image Subtype.val, x ∈ U := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  have e := h _ sub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at e
  rw [neighborhood,Finset.card_subtype,Finset.filter_true_of_mem]
  · exact e
  · intro y hy
    exact (C.mem_N.mp hy).1

/-- A perfect matching of the residual induced bipartite graph. -/
theorem perfect (h : C.Hall U) :
    ∃ m : W → W, Involutive m ∧ ∀ x ∈ U, m x ∈ U ∧ C.edge x (m x) := by
  have rev (A : Finset U) (y : U) :
      y ∈ C.neighborhood U A ↔ ∃ x ∈ A, C.edge y x := by
    rw [C.neighbors]
    exact exists_congr fun _ => and_congr_right fun _ => ⟨C.edge_symm,C.edge_symm⟩
  obtain ⟨g,hg⟩ := Comeager.matching_of_finite_hall (fun x y : U => C.edge x y)
    (C.neighborhood U) (C.neighborhood U) C.neighbors rev (C.hall_subtype h) (C.hall_subtype h)
  let f : U → U := fun x => if C.side x then g x else g.symm x
  have edges (x : U) : C.edge x (f x) := by
    unfold f
    split
    · exact hg x
    · have e := hg (g.symm x)
      rw [g.apply_symm_apply] at e
      exact C.edge_symm e
  have inv : Involutive f := by
    intro x
    have diff : C.side (f x) ≠ C.side x := by
      obtain ⟨hne,i,hi⟩ := edges x
      rw [← hi]
      exact C.flip i x (by rw [hi]; exact hne.symm)
    cases ex : C.side x with
    | false =>
      have ey : C.side (f x) = true := by
        rw [ex] at diff
        exact Bool.eq_true_of_not_eq_false diff
      change (if C.side (f x) then g (f x) else g.symm (f x)) = x
      rw [ite_eq_left ey,show f x = g.symm x by simp [f,ex],g.apply_symm_apply]
    | true =>
      have ey : C.side (f x) ≠ true := by rwa [ex] at diff
      change (if C.side (f x) then g (f x) else g.symm (f x)) = x
      rw [ite_eq_right ey,show f x = g x by simp [f,ex],g.symm_apply_apply]
  let m : W → W := fun x => if hx : x ∈ U then (f ⟨x,hx⟩).val else x
  have at_mem (x : U) : m x = (f x).val := by simp [m,x.property]
  refine ⟨m,?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · change m (m (⟨x,hx⟩ : U)) = x
      rw [at_mem,at_mem,inv]
    · simp [m,hx]
  · intro x hx
    change m (⟨x,hx⟩ : U) ∈ U ∧ C.edge x (m (⟨x,hx⟩ : U))
    rw [at_mem]
    exact ⟨(f ⟨x,hx⟩).property,edges ⟨x,hx⟩⟩

theorem remove_pair {m : W → W} (inv : Involutive m)
    (hm : ∀ x ∈ U, m x ∈ U ∧ C.edge x (m x)) (x : W) :
    C.Hall (U \ {x,m x}) := by
  intro A hA
  apply Finset.card_le_card_of_injOn m _ inv.injective.injOn
  intro y hy
  obtain ⟨hu,hn⟩ := hA y hy
  obtain ⟨hmu,e⟩ := hm y hu
  refine C.mem_N.mpr ⟨⟨hmu,?_⟩,y,hy,e⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hn ⊢
  rintro (h|h)
  · exact hn (.inr ((inv y).symm.trans (congrArg m h)))
  · exact hn (.inl (inv.injective h))

theorem mate (h : C.Hall U) {x : W} (hx : x ∈ U) :
    ∃ i, C.τ i x ≠ x ∧ C.τ i x ∈ U ∧ C.Hall (U \ {x,C.τ i x}) := by
  obtain ⟨m,inv,hm⟩ := C.perfect h
  obtain ⟨hy,ne,i,e⟩ := hm x hx
  exact ⟨i,by rw [e]; exact ne.symm,by rw [e]; exact hy,
    by rw [e]; exact C.remove_pair inv hm x⟩

end Paper7.Sparse.Chart
