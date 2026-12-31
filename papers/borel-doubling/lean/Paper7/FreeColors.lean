import Paper7.Packing

/-! # Paper 7, §7.5. Clopen separation on the free part

Use one coordinate per nonidentity element. For its two neighbors,
a greedy clopen independent set suffices. The pair of membership bits
at x and its successor separates consecutive points. -/

noncomputable section
open Set Function TopologicalSpace Classical
namespace Paper7.Extension
variable {Y : Type} [TopologicalSpace Y]

def grow (f : Y ≃ₜ Y) (U : ℕ → Set Y) : ℕ → Set Y
  | 0 => ∅
  | i+1 => grow f U i ∪ (U i \ ((f ⁻¹' grow f U i) ∪ (f.symm ⁻¹' grow f U i)))

theorem maximal (f : Y ≃ₜ Y) (U : ℕ → Set Y) (hu : ∀ i, IsClopen (U i))
    (cover : ∀ y, ∃ i, y ∈ U i) (sep : ∀ i x, x ∈ U i → f x ∉ U i) :
    ∃ S : Set Y, IsClopen S ∧ (∀ y ∈ S, f y ∉ S) ∧
      ∀ y, y ∉ S → f y ∈ S ∨ f.symm y ∈ S := by
  have mono : Monotone (grow f U) := monotone_nat_of_le_succ fun i => by
    rw [grow]
    exact subset_union_left
  have cl (i) : IsClopen (grow f U i) := by
    induction i with
    | zero => exact isClopen_empty
    | succ i ih =>
      rw [grow]
      exact ih.union ((hu i).diff
        ((ih.preimage f.continuous).union (ih.preimage f.symm.continuous)))
  have ind (i) : ∀ y ∈ grow f U i, f y ∉ grow f U i := by
    induction i with
    | zero => simp [grow]
    | succ i ih =>
      rw [grow]
      intro x hx h
      rcases hx with a|a <;> rcases h with b|b
      · exact ih x a b
      · exact b.2 (.inr (show f.symm (f x) ∈ grow f U i by simpa using a))
      · exact a.2 (.inl b)
      · exact sep i x a.1 b.1
  let S := ⋃ i, grow f U i
  have so : IsOpen S := isOpen_iUnion fun i => (cl i).2
  have indep (y) (a : y ∈ S) (b : f y ∈ S) : False := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp a
    obtain ⟨j,hj⟩ := mem_iUnion.mp b
    exact ind (max i j) y (mono (le_max_left i j) hi) (mono (le_max_right i j) hj)
  have hit (y) (hy : y ∉ S) : f y ∈ S ∨ f.symm y ∈ S := by
    obtain ⟨i,h⟩ := cover y
    by_contra! eh
    apply hy
    apply mem_iUnion.mpr
    refine ⟨i+1,?_⟩
    rw [grow]
    exact .inr ⟨h,fun e => e.elim (fun a => eh.1 (mem_iUnion.mpr ⟨i,a⟩))
      (fun a => eh.2 (mem_iUnion.mpr ⟨i,a⟩))⟩
  refine ⟨S,⟨isOpen_compl_iff.mp ?_,so⟩,indep,hit⟩
  have eq : Sᶜ = (f ⁻¹' S) ∪ (f.symm ⁻¹' S) := by
    ext x
    exact ⟨hit x,fun e hx => e.elim (indep x hx) fun a =>
      indep (f.symm x) a (by simpa using hx)⟩
  rw [eq]
  exact (so.preimage f.continuous).union (so.preimage f.symm.continuous)

variable [SecondCountableTopology Y] [ZeroDimensionalSpace Y] [T1Space Y] [Nonempty Y]

abbrev Color := Bool × Bool
theorem separate_three (f : Y ≃ₜ Y) (hf : ∀ y, f y ≠ y) :
    ∃ c : Y → Color, Continuous c ∧ (∀ y, c y ≠ (true,true)) ∧ ∀ y, c y ≠ c (f y) := by
  have nb (x : Y) : ∃ U : Set Y, IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, f y ∉ U := by
    obtain ⟨V,hv,hx,hs⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
      (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({f x} : Set Y)ᶜ from (hf x).symm))
    have h : IsClopen V := hv
    exact ⟨V \ f ⁻¹' V,h.diff (h.preimage f.continuous),⟨hx,fun e => hs e rfl⟩,
      fun _ a b => a.2 b.1⟩
  choose V hv hx hs using nb
  obtain ⟨s,hc,he⟩ := isLindelof_univ.elim_countable_subcover V (fun i => (hv i).2)
    (fun y _ => mem_iUnion.mpr ⟨y,hx y⟩)
  obtain ⟨x,h,_⟩ := mem_iUnion₂.mp (he (mem_univ (Classical.arbitrary Y)))
  obtain ⟨u,rfl⟩ := hc.exists_eq_range ⟨x,h⟩
  have cover (y) : ∃ i, y ∈ V (u i) := by
    obtain ⟨_,⟨i,rfl⟩,a⟩ := mem_iUnion₂.mp (he (mem_univ y))
    exact ⟨i,a⟩
  obtain ⟨S,hS,ind,hit⟩ := maximal f (V ∘ u) (fun _ => hv _) cover (fun _ => hs _)
  let b (x) := decide (x ∈ S)
  have cb : Continuous b := (continuous_bool_rng true).mpr (by
    have e : b ⁻¹' {true} = S := by ext; simp [b]
    rw [e]; exact hS)
  refine ⟨fun y => (b y,b (f y)),cb.prodMk (cb.comp f.continuous),?_,?_⟩
  · intro x e
    have a : x ∈ S := by simpa [b] using congrArg Prod.fst e
    exact ind _ a (by simpa [b] using congrArg Prod.snd e)
  intro x e
  have a : x ∈ S ↔ f x ∈ S := by simpa [b] using congrArg Prod.fst e
  have d : f x ∈ S ↔ f (f x) ∈ S := by simpa [b] using congrArg Prod.snd e
  have no : f x ∉ S := fun h => ind x (a.mpr h) h
  rcases hit _ no with h|h
  · exact no (d.mpr h)
  · exact no (a.mp (by simpa using h))

theorem separate (f : Y ≃ₜ Y) (hf : ∀ y, f y ≠ y) :
    ∃ c : Y → Color, Continuous c ∧ ∀ y, c y ≠ c (f y) := by
  obtain ⟨c,h,_,s⟩ := separate_three f hf
  exact ⟨c,h,s⟩

end Paper7.Extension
