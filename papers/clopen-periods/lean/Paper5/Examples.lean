import Paper5.ExactModels
import Paper5.Corollaries
import Paper5.Realization

/-!
# Checks against the statements and examples in the manuscript
-/

namespace Paper5

/-- Figure 1. Counts one and two are isolated. Counts three and five
agree, three and four differ, and the first stack that doubles is four. -/
theorem figure_one :
    ∃ (_ : MulAction (FreeGroup ℕ) (ℕ → Bool)) (_ : ContinuousConstSMul (FreeGroup ℕ) (ℕ → Bool)),
      period (FreeGroup ℕ) (ℕ → Bool) = 2 ∧
      (∀ i j, 1 ≤ i → i ≤ 2 → Equidecomp (FreeGroup ℕ) (ℕ → Bool) i j → i = j) ∧
      Equidecomp (FreeGroup ℕ) (ℕ → Bool) 3 5 ∧
      ¬Equidecomp (FreeGroup ℕ) (ℕ → Bool) 3 4 ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ Equidecomp (FreeGroup ℕ) (ℕ → Bool) n (n+n)} 4 := by
  obtain ⟨a,c,hp,h⟩ := Model.proposition2 (q := 3) (k := 2) (by decide) (by decide)
  refine ⟨a,c,hp,?_,(h 3 5 (by decide)).mpr (by norm_num),?_,
    ⟨by decide,(h 4 8 (by decide)).mpr (by norm_num)⟩,?_⟩
  · intro i j _ hi e
    by_contra ne
    exact (by omega : ¬3 ≤ i) ((h i j ne).mp e).1
  · intro e
    have := (h 3 4 (by decide)).mp e
    norm_num at this
  · rintro n ⟨hn,he⟩
    have := (h n (n+n) (by omega)).mp he
    norm_num at this
    omega

/-- In the absence of invariant probability the geometric hypothesis
is exactly equivalent to comparison on constant stacks. See also the direct
proof of A(d) in AmenableComparison. -/
theorem comparison_iff_twoCopies {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [Nonempty X] (h : ¬HasInvariantProbability Γ X) : Comparison Γ X ↔ TwoCopies Γ X := by
  refine ⟨fun hc => twoCopies_of_comparison hc h,fun ht a b e => ?_⟩
  by_cases hb : 1 ≤ b
  · exact (ht.fits.all a).trans (.of_le _ _ hb)
  have h0 : b = 0 := by omega
  subst b
  obtain ⟨d,_,J,_,P,g,_,hs,ht'⟩ := e
  have empty (i : J) : P i = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    let z := motion (g i) x
    have hx' : z ∈ motion (g i) '' P i := ⟨x,hx,rfl⟩
    have hle := (Finset.single_le_sum (f := fun j => stack (motion (g j) '' P j) 1 z)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (ht' z).le
    simp [hx',height,stack] at hle
  have he := hs (Classical.arbitrary X)
  simp [empty,stack,height] at he
  exact .of_le _ _ (by omega)

end Paper5
