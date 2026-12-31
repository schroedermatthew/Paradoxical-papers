import Paper5.ReductionDichotomy

/-! # One end and finite edge boundaries

The cut definition with arbitrary finite right steps follows from a
finite boundary for the chosen generators. Only vertices on the inside
of the boundary need be supplied.
-/

namespace Paper5.Reduction
open Classical Finset
open scoped Pointwise
variable {G : Type} [Group G] {A : Set G} {S : Finset G}

theorem cut_of_steps (gen : Subgroup.closure (S : Set G) = ⊤)
    (sym : ∀ s ∈ S, s⁻¹ ∈ S) (D : Set G) (hd : D.Finite)
    (h : ∀ x ∈ A, ∀ s ∈ S, x*s ∉ A → x ∈ D) : Cut A := by
  have step (s : G) : ∃ F : Set G, F.Finite ∧ ∀ x ∉ F, x*s ∈ A ↔ x ∈ A := by
    have hs : s ∈ Subgroup.closure (S : Set G) := by rw [gen]; trivial
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      refine ⟨D ∪ (· * s) ⁻¹' D,hd.union (hd.preimage (mul_left_injective s).injOn),
        fun x hx => ⟨fun hxs => ?_,fun hx' => ?_⟩⟩
      · by_contra n
        exact hx (.inr (h _ hxs _ (sym s hs) (by rwa [mul_inv_cancel_right])))
      · by_contra n
        exact hx (.inl (h x hx' _ hs n))
    | one => exact ⟨∅,Set.finite_empty,fun x _ => by simp⟩
    | mul s t _ _ i j =>
      obtain ⟨U,hu,a⟩ := i
      obtain ⟨V,hv,b⟩ := j
      refine ⟨U ∪ (· * s) ⁻¹' V,hu.union (hv.preimage (mul_left_injective s).injOn),?_⟩
      intro x hx
      rw [← mul_assoc,b _ (fun z => hx (.inr z)),a _ (fun z => hx (.inl z))]
    | inv s _ i =>
      obtain ⟨U,hu,a⟩ := i
      refine ⟨(· * s⁻¹) ⁻¹' U,hu.preimage (mul_left_injective _).injOn,fun x hx => ?_⟩
      simpa using (a _ hx).symm
  choose F hF hf using step
  intro T
  let fin := T.finite_toSet.biUnion (fun t _ => hF t)
  refine ⟨fin.toFinset,fun x hx s hs => hf s x ?_⟩
  exact fun z => hx ((Set.Finite.mem_toFinset _).mpr
    (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,z⟩⟩))

theorem cut_of_generators (e : Expands S) (D : Set G) (hd : D.Finite)
    (h : ∀ x ∈ A, ∀ s ∈ S, x*s ∉ A → x ∈ D) : Cut A :=
  cut_of_steps e.gen e.symm D hd h

theorem OneEnd.finite_or_finite_compl (o : OneEnd G) (e : Expands S)
    (D : Set G) (hd : D.Finite) (h : ∀ x ∈ A, ∀ s ∈ S, x*s ∉ A → x ∈ D) :
    A.Finite ∨ Aᶜ.Finite :=
  or_iff_not_imp_left.mpr (o A (cut_of_generators e D hd h))

end Paper5.Reduction
