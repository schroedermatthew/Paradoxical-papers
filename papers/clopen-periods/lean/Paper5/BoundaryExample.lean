import Paper5.Boundary
import Paper5.Charges
import Paper5.Threshold

/-!
# Paper 5, §3.2. The free boundary example

The first-letter decomposition also works on an arbitrary space with
an equivariant map to the boundary, as needed in §9.2.
-/

namespace Paper5.Boundary

open Paper4

variable {κ : Type} {Γ X : Type*} [Group Γ] [TopologicalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]

/-- Pull the `2r` first-letter cylinders back along an equivariant map. -/
theorem equidecomp_of_map [Fintype κ] (ρ : FreeGroup κ →* Γ) (p : C(X, ends κ))
    (he : ∀ g x, p (ρ g • x) = g • p x) : Equidecomp Γ X 1 (Fintype.card κ) := by
  classical
  let A := fun t => p ⁻¹' cylinder t
  let g := fun t : κ × Bool => cond t.2 1 (ρ (FreeGroup.of t.1))
  apply equidecomp_iff.mpr
  refine ⟨κ × Bool, inferInstance, A, g, fun t => (clopen_cylinder t).preimage p.continuous, ?_, ?_⟩
  · intro x
    rw [← stack_univ]
    apply count_split
    · exact fun _ _ => Set.mem_univ _
    intro _
    obtain ⟨t, ht⟩ := (equation6 κ).cover (p x) (Set.mem_univ _)
    exact ⟨t, ht, fun u hu => (equation6 κ).disjoint _ _ _ hu ht⟩
  · intro y
    have pair (i : κ) : ∑ b : Bool, stack (motion (g (i,b)) '' A (i,b)) 1 y = 1 := by
      have h₁ : y ∈ motion (g (i,true)) '' A (i,true) ↔ p y ∈ cylinder (i,true) := by
        simp [g, A]
      have h₂ : y ∈ motion (g (i,false)) '' A (i,false) ↔
          (FreeGroup.of i)⁻¹ • p y ∈ cylinder (i,false) := by
        rw [← he, map_inv]
        change y ∈ motion (ρ (FreeGroup.of i)) '' A (i,false) ↔
          (ρ (FreeGroup.of i))⁻¹ • y ∈ A (i,false)
        exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, motion_apply, inv_smul_smul]; exact hx,
          fun h => ⟨_, h, smul_inv_smul _ _⟩⟩
      have h₃ := (equation6 κ).toIsPacking.pair_iff (g := FreeGroup.of) i (p y)
      rw [Fintype.sum_bool]
      by_cases ht : (FreeGroup.of i)⁻¹ • p y ∈ cylinder (i,false) <;> simp [stack, h₁, h₂, h₃, ht]
    rw [Fintype.sum_prod_type]
    simp_rw [pair]
    simp [height]

theorem equidecomp (κ : Type) [Fintype κ] :
    Equidecomp (FreeGroup κ) (ends κ) 1 (Fintype.card κ) :=
  equidecomp_of_map (MonoidHom.id _) (ContinuousMap.id _) (fun _ _ => rfl)

theorem period_words (κ : Type*) [Fintype κ] : period (FreeGroup κ) (Word κ) = 0 :=
  (lemma1a κ).infinite_period

/-- The boundary has period `r - 1`, with rank one giving infinite period. -/
theorem period_ends (κ : Type) [Fintype κ] [Nonempty κ] :
    period (FreeGroup κ) (ends κ) = Fintype.card κ - 1 := by
  refine Nat.dvd_antisymm ?_ (lemma1b κ).zmod_dvd_period
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub Fintype.card_pos]
  exact (equidecomp κ).dvd

/-- The opening example. One copy makes four, then seven. One cannot
double, whereas a stack of three doubles. -/
theorem rank_four :
    period (FreeGroup (Fin 4)) (ends (Fin 4)) = 3 ∧
    Equidecomp (FreeGroup (Fin 4)) (ends (Fin 4)) 1 4 ∧
    Equidecomp (FreeGroup (Fin 4)) (ends (Fin 4)) 1 7 ∧
    ¬ Equidecomp (FreeGroup (Fin 4)) (ends (Fin 4)) 1 2 ∧
    Equidecomp (FreeGroup (Fin 4)) (ends (Fin 4)) 3 6 := by
  have hp : period (FreeGroup (Fin 4)) (ends (Fin 4)) = 3 := by simp [period_ends]
  have h : Equidecomp (FreeGroup (Fin 4)) (ends (Fin 4)) 1 4 := by
    simpa using equidecomp (Fin 4)
  refine ⟨hp, h, h.trans (h.add_right 3), ?_, h.add_right 2⟩
  intro hd
  have e := hd.dvd
  norm_num [hp] at e

end Paper5.Boundary
