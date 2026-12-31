import Paper2.Chart
noncomputable section
open Classical
namespace Paper2.Chart

variable {P I : Type*} [MeasurableSpace P] {τ : I → P → P}

def free (B : Chart τ) (S : Set P) : Set P :=
  B.D ∩ ⋂ i, (B.e i ⁻¹' S)ᶜ

theorem free_measurable (B : Chart τ) {S : Set P} (h : MeasurableSet S) :
    MeasurableSet (B.free S) :=
  B.borel.inter (MeasurableSet.iInter fun i => (h.preimage (B.e i).measurable).compl)

variable (C : ℕ → Chart τ)

def used : ℕ → Set P := Nat.rec ∅ (fun n S => S ∪ ⋃ i, (C n).e i '' (C n).free S)

def patch (n : ℕ) (i : Fin (C n).n) := (C n).e i '' (C n).free (used C n)

theorem used_succ (n : ℕ) : used C (n+1) = used C n ∪ ⋃ i, patch C n i := rfl

theorem used_mono : Monotone (used C) :=
  monotone_nat_of_le_succ (fun n => by rw [used_succ]; exact Set.subset_union_left)

theorem used_measurable (n : ℕ) : MeasurableSet (used C n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n h =>
    rw [used_succ]
    exact h.union (MeasurableSet.iUnion fun i =>
      (C n).e i |>.measurableSet_image.mpr ((C n).free_measurable h))

theorem patch_measurable (n : ℕ) (i : Fin (C n).n) : MeasurableSet (patch C n i) :=
  ((C n).e i).measurableSet_image.mpr ((C n).free_measurable (used_measurable C n))

theorem patch_earlier {n m : ℕ} {i : Fin (C n).n} {j : Fin (C m).n} {x : P}
    (hx : x ∈ patch C n i) (hy : x ∈ patch C m j) : ¬n < m := by
  intro h
  have hu : x ∈ used C (n+1) := by
    rw [used_succ]
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,hx⟩)
  obtain ⟨y,hy,rfl⟩ := hy
  exact Set.mem_iInter.mp hy.2 j (used_mono C h hu)

def locus : Set P := ⋃ n, ⋃ i, patch C n i

theorem locus_measurable : MeasurableSet (locus C) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion (patch_measurable C n)

theorem subset_locus (n : ℕ) : used C n ⊆ locus C := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    rw [used_succ]
    exact Set.union_subset ih (Set.subset_iUnion (fun m => ⋃ j, patch C m j) n)

theorem hit (n : ℕ) (i : Fin (C n).n) {x : P} (hx : x ∈ (C n).D) : ∃ i, (C n).e i x ∈ locus C
    := by
  by_cases h : x ∈ (C n).free (used C n)
  · exact ⟨i,Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨i,⟨x,h,rfl⟩⟩⟩⟩
  · unfold free at h
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,
      Set.mem_preimage,hx,true_and,not_forall,not_not] at h
    obtain ⟨j,hj⟩ := h
    exact ⟨j,subset_locus C n hj⟩

theorem selection [MeasurableSpace I] [Nonempty I] :
    ∃ a : P → I, Measurable a ∧ ∀ n i, ∀ x ∈ patch C n i, a x = (C n).c i := by
  let o : I := Classical.arbitrary I
  have ex (x : P) : ∃ k, (x ∉ locus C → k = o) ∧
      ∀ n i, x ∈ patch C n i → k = (C n).c i := by
    by_cases hx : x ∈ locus C
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
      refine ⟨(C n).c i,fun h => (h hx).elim,?_⟩
      intro m j hj
      have hm := patch_earlier C hi hj
      have hn' := patch_earlier C hj hi
      obtain rfl : m = n := by omega
      have he : i = j := by
        by_contra h
        exact Set.disjoint_left.mp ((C _).disjoint h)
          (Set.image_mono Set.inter_subset_left hi) (Set.image_mono Set.inter_subset_left hj)
      rw [he]
    · exact ⟨o,fun _ => rfl,fun n i h =>
        (hx (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨i,h⟩⟩)).elim⟩
  choose a ha using ex
  refine ⟨a,?_,fun n i x => (ha x).2 n i⟩
  intro A _
  have eq : a ⁻¹' A = (⋃ _ : o ∈ A, (locus C)ᶜ) ∪
      (⋃ n, ⋃ i, ⋃ _ : (C n).c i ∈ A, patch C n i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union,Set.mem_iUnion,Set.mem_compl_iff]
    constructor
    · intro h
      by_cases hx : x ∈ locus C
      · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
        exact Or.inr ⟨n,i,(ha x).2 n i hi ▸ h,hi⟩
      · exact Or.inl ⟨(ha x).1 hx ▸ h,hx⟩
    · rintro (⟨h,hx⟩ | ⟨n,i,h,hx⟩)
      · rwa [(ha x).1 hx]
      · rwa [(ha x).2 n i hx]
  rw [eq]
  exact (MeasurableSet.iUnion fun _ => (locus_measurable C).compl).union
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => patch_measurable C n i)


theorem cycles [MeasurableSpace I] [Nonempty I] :
    ∃ a : P → I, Measurable a ∧ ∀ x ∈ locus C,
      τ (a x) x ∈ locus C ∧ a (τ (a x) x) ≠ a x ∧
      ∃ p : ℕ, 0 < p ∧ (fun y => τ (a y) y)^[p] x = x := by
  obtain ⟨a,ha,hs⟩ := selection C
  refine ⟨a,ha,?_⟩
  intro y hy
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
  obtain ⟨x,hx,rfl⟩ := hi
  have hm (j) : a ((C n).e j x) = (C n).c j := hs n j _ ⟨x,hx,rfl⟩
  have step (j) : τ (a ((C n).e j x)) ((C n).e j x) = (C n).e ((C n).next j) x := by
    rw [hm]; exact (C n).step j x hx.1
  rw [step]
  refine ⟨Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨_,⟨x,hx,rfl⟩⟩⟩,?_,?_⟩
  · rw [hm,hm]
    exact (C n).distinct i
  · have it (p : ℕ) : (fun y => τ (a y) y)^[p] ((C n).e i x) =
        (C n).e (((C n).next ^ p) i) x := by
      induction p with
      | zero => rfl
      | succ p ih =>
        rw [Function.iterate_succ_apply',ih,pow_succ']
        exact step _
    exact ⟨orderOf (C n).next, orderOf_pos _, by rw [it,pow_orderOf_eq_one]; rfl⟩

open Paper2.Marks in
theorem hits_locus
    (h : ∀ x, ∃ w n i, walk τ w x ∈ (C n).e i '' (C n).D) :
    ∀ x, ∃ w, walk τ w x ∈ locus C := by
  intro x
  obtain ⟨w,n,i,y,hy,he⟩ := h x
  obtain ⟨j,hj⟩ := hit C n i hy
  obtain ⟨u,hu⟩ := (C n).connected i j y hy
  exact ⟨u ++ w,by rwa [walk_append,← he,hu]⟩

end Paper2.Chart
