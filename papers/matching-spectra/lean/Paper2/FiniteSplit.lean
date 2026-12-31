import Paper2.Splitting
import Paper2.Refinement

/-! From binary splitting to a prescribed finite family of values, including
zero entries. The empty family is possible precisely on the empty clopen. -/
namespace Paper2.Pairing.Splitting
open Avoidance
variable {X Q : Type*} [TopologicalSpace X] [AddCommMonoid Q]
  {μ : Set X → Q} {U : Set X}

theorem split_fin (h : Splitting μ) (hu : IsClopen U) {n : ℕ}
    (a : Fin n → Q) (he : ∑ i, a i = μ U) :
    ∃ P : Fin n → Set X, (∀ i, IsClopen (P i)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = U ∧
      ∀ i, μ (P i) = a i := by
  induction n generalizing U with
  | zero =>
    have hn : ¬U.Nonempty := fun hn => h.detects _ hu hn (by simpa using he.symm)
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨fun _ => ∅,by simp,fun i => Fin.elim0 i,by simp,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at he
    obtain ⟨D,hd,h₀,h₁⟩ := h.split_value U hu _ _ he
    obtain ⟨P,hp,hdj,hU,hv⟩ := ih (hu.diff hd) (fun i => a i.succ) h₁.symm
    have hsep (i : Fin n) : Disjoint (U ∩ D) (P i) := by
      have hs : P i ⊆ U \ D := hU ▸ Set.subset_iUnion P i
      exact Set.disjoint_left.mpr fun _ hx hy => (hs hy).2 hx.2
    refine ⟨Fin.cons (U ∩ D) P, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hu.inter hd
      | succ i => simpa using hp i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · rename_i j
        exact fun _ => by simpa using hsep j
      · rename_i i
        exact fun _ => by simpa using (hsep i).symm
      · rename_i i j
        intro hij
        simpa using @hdj i j (fun heq => hij (congrArg Fin.succ heq))
    · rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
      simp [Function.comp_def,hU]
    · intro i
      cases i using Fin.cases with
      | zero => exact h₀
      | succ i => simpa using hv i

theorem split_family (h : Splitting μ) (hu : IsClopen U) {I : Type*} [Fintype I]
    (a : I → Q) (he : ∑ i, a i = μ U) :
    ∃ P : I → Set X, (∀ i, IsClopen (P i)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = U ∧
      ∀ i, μ (P i) = a i := by
  let e := Fintype.equivFin I
  obtain ⟨P,hp,hd,hU,hv⟩ := h.split_fin hu (a ∘ e.symm) ((e.symm.sum_comp a).trans he)
  refine ⟨P ∘ e,fun i => hp _,fun _ _ hij => hd (e.injective.ne hij),?_,?_⟩
  · exact (e.surjective.iUnion_comp P).trans hU
  · intro i
    simpa using hv (e i)

end Paper2.Pairing.Splitting
