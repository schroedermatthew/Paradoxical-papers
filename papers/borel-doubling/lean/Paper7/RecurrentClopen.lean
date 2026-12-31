import Paper7.Capped
import Paper7.RecurrentConsequences

/-! # Paper 7, §7.6. Clopen realization from the free minimal action

Theorem A determines the clopen comparisons and equivalences on positive
counts. Nonemptiness determines the missing rows and columns at zero.
This construction requires neither of the external realization inputs.
-/

open Set
namespace Paper7.Capped

/-- Extend the positive-count classification to the full clopen tables. -/
theorem realizes_of_spectrum {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X]
    [MulAction (FreeGroup ℕ) X] [MeasurableSpace X] (c : CantorAction X)
    (s : Copies.Spectrum (FreeGroup ℕ) X n) : Realizes n X := by
  obtain ⟨x⟩ := c.1
  let : CompactSpace X := c.2.1
  refine ⟨c,?_,?_⟩
  · intro i j
    cases j with
    | succ j => exact s.clopen_packing i (j+1) (by omega)
    | zero =>
      constructor
      · rintro ⟨l,_⟩
        cases i with
        | zero => exact Or.inl le_rfl
        | succ i => exact Fin.elim0 (l (x,0)).2
      · intro h
        exact Stone.Pack.inclusion (by omega)
  · intro i j
    cases i <;> cases j
    · exact ⟨fun _ => rfl,fun _ => ClopenEquiv.refl _ _ _⟩
    · constructor
      · rintro ⟨l,_,_,_,surj⟩
        obtain ⟨p,_⟩ := surj (x,0)
        exact Fin.elim0 p.2
      · intro h
        omega
    · constructor
      · rintro ⟨l,_⟩
        exact Fin.elim0 (l (x,0)).2
      · intro h
        omega
    · rw [s.clopen_equivalence _ _ (by omega) (by omega)]
      omega

/-- The realization can be chosen free, even though the clopen table
only asks for topological freeness. -/
theorem free_clopen_realization (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FreeGroup ℕ) X),
      Realizes n X ∧ ∀ g : FreeGroup ℕ, g ≠ 1 → ∀ x : X, g • x ≠ x := by
  obtain ⟨A,_,ne,compact,metric,zero,perfect,cont,minimal,free,_,spec,_⟩ :=
    Recurrent.free_minimal_consequences n hn
  let : MeasurableSpace A.K := borel _
  refine ⟨A.K,_,_,realizes_of_spectrum hn ?_ spec,free⟩
  refine ⟨ne,compact,metric,zero,perfect,cont,minimal,?_⟩
  intro g hg
  exact eq_empty_of_forall_notMem fun x hx => free g hg x (interior_subset hx)

theorem free_clopen_threshold (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FreeGroup ℕ) X), Realizes n X := by
  obtain ⟨X,t,a,r,_⟩ := free_clopen_realization n hn
  exact ⟨X,t,a,r⟩

/-- Both thresholds hold on the same free minimal Cantor action. -/
theorem free_clopen_threshold_iff (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FreeGroup ℕ) X),
      Realizes n X ∧ (∀ g : FreeGroup ℕ, g ≠ 1 → ∀ x : X, g • x ≠ x) ∧
      ∀ k : ℕ, (Stone.Pack (FreeGroup ℕ) (univ : Set X) (k+1) k ↔ n ≤ k) ∧
        (ClopenEquiv (FreeGroup ℕ) X (k+1) k ↔ n ≤ k) := by
  obtain ⟨X,t,a,r,free⟩ := free_clopen_realization n hn
  exact ⟨X,t,a,r,free,r.threshold⟩

end Paper7.Capped
