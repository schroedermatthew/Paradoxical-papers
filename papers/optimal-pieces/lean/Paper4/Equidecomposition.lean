import Paper4.ClopenHall

/-!
# Paper 4: comparing two clopen sets (Section 12.4)
-/

namespace Paper4

open Topology

/-- Two sets are equidecomposable with `N` pieces of a given kind. Pieces may be empty, so `N` is an upper bound for the number of
nonempty pieces. -/
def Equidecomposable (Γ : Type*) {Z : Type*} [Group Γ] [MulAction Γ Z] (good : Set Z → Prop) (P Q : Set Z) (N : ℕ) : Prop :=
  ∃ (s : Fin N → Γ) (A : Fin N → Set Z), IsRowMatching P (fun _ : Unit => Q) (fun _ => ()) s A ∧ ∀ i, good (A i)

variable {Γ Z : Type*} [Group Γ] [MulAction Γ Z]

/-- A finite list of motions takes finite subsets of `P` to larger sets in `Q`. -/
def ExpandsInto {ι : Type*} (P Q : Set Z) (u : ι → Γ) (η : ℝ) : Prop :=
  ∀ F N : Finset Z, (∀ x ∈ F, x ∈ P) → (∀ x ∈ F, ∀ i, u i • x ∈ Q → u i • x ∈ N) → (1 + η) * (F.card : ℝ) ≤ N.card

/-- **Expansion in both directions is enough.** -/
theorem equidecomposable_of_expandsInto [TopologicalSpace Z] [ContinuousConstSMul Γ Z] [T2Space Z] [RegularSpace Z]
    [Countable Z] {P Q : Set Z} (hP : IsClopen P) (hQ : IsClopen Q) {ι ι' : Type*} [Fintype ι] [Fintype ι'] {u : ι → Γ}
    {u' : ι' → Γ} {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') (hu : ExpandsInto P Q u η) (hu' : ExpandsInto Q P u' η') :
    Equidecomposable Γ IsClopen P Q (Fintype.card ι + Fintype.card ι') := by
  classical
  let s : ι ⊕ ι' → Γ := Sum.elim u fun i => (u' i)⁻¹
  have hexp : Expands P (fun _ : Unit => Q) (fun _ => ()) s (1 + min η η') := by
    constructor
    · intro E Y hE hY
      have h1 := hu E (Y.image Prod.snd) hE fun x hx i hi => Finset.mem_image.2 ⟨_, hY x hx (Sum.inl i) hi, rfl⟩
      have h2 : ((Y.image Prod.snd).card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_image_le
      exact (mul_le_mul_of_nonneg_right (by linarith [min_le_left η η']) (Nat.cast_nonneg _)).trans (h1.trans h2)
    · intro F X hF hX
      have h1 := hu' (F.image Prod.snd) X (fun y hy => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        exact hF q hq) fun y hy i hi => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        have h2 := hX q hq (Sum.inr i) rfl
        change (u' i)⁻¹⁻¹ • q.2 ∈ P → (u' i)⁻¹⁻¹ • q.2 ∈ X at h2
        rw [inv_inv] at h2
        exact h2 hi
      have h2 : (F.image Prod.snd).card = F.card := Finset.card_image_of_injective _ fun p q e => Prod.ext rfl e
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_right (by linarith [min_le_right η η']) (Nat.cast_nonneg _)).trans h1
  obtain ⟨A, hA, hAc⟩ := clopenHall hP (fun _ => hQ) (lt_min hη hη') hexp
  let e : Fin (Fintype.card ι + Fintype.card ι') ≃ ι ⊕ ι' := (Fintype.equivFinOfCardEq Fintype.card_sum).symm
  refine ⟨fun i => s (e i), fun i => A (e i), ⟨fun i => hA.subset _, fun x hx => ?_, fun i => hA.maps _, fun j y hy => ?_⟩,
    fun i => hAc _⟩
  · obtain ⟨i, hi, hi'⟩ := hA.source x hx
    exact ⟨e.symm i, by simpa using hi, fun k hk => by rw [Equiv.eq_symm_apply]; exact hi' _ hk⟩
  · obtain ⟨i, hi, hi'⟩ := hA.target j y hy
    exact ⟨e.symm i, by simpa using hi, fun k hk => by rw [Equiv.eq_symm_apply]; exact hi' _ hk⟩

end Paper4
