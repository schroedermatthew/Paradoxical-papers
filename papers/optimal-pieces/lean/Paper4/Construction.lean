import Paper4.CapChoice
import Paper4.Glue
import Paper4.ClopenHall
import Paper4.RationalMotions

/-!
# Paper 4: the construction with `4 m - 2` pieces (Sections 5 and 6)
-/

namespace Paper4

open MulAction FreeGroup Topology
open scoped RealInnerProductSpace

theorem Expands.mono {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ}
    {a a' : ℝ} (h : Expands S T row s a) (ha : a' ≤ a) : Expands S T row s a' where
  source E Y h1 h2 := (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h.source E Y h1 h2)
  target F X h1 h2 := (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h.target F X h1 h2)

section Outer

variable {J X : Type*} [MulAction (Rot J) X] {t : Equiv.Perm X} {U R C G : Set X} {κ : X → ℕ} {c : X} {L : ℕ}

/-- **The expansion of the graph in Section 5.5.** The hypotheses on `s` say that the labels act as the identity, as `b`,
as `t` and as the three rotations of each of the other rows. -/
theorem CapSystem.expands [Finite J] [Nonempty J] (h : CapSystem (J := J) t U R C G κ c L) {Γ : Type*} [Group Γ]
    [MulAction Γ X] {j₀ : J} {s : Label J j₀ → Γ} (h0 : ∀ x : X, s (Sum.inl (Sum.inl 0)) • x = x)
    (h1 : ∀ x : X, s (Sum.inl (Sum.inl 1)) • x = rotB J • x) (h2 : ∀ x : X, s (Sum.inl (Sum.inl 2)) • x = t x)
    (hr : ∀ (p : J × Fin 3) (x : X), s (Sum.inl (Sum.inr p)) • x = rot p.1 p.2 • x) :
    Expands (outerSources U R C s) (outerTargets U R C) (fun i => labelRow j₀ (Sum.inl i)) (fun i => s (Sum.inl i))
      (1 + 1 / (1200 * L)) := by
  classical
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast h.L_pos
  have hsrc : ∀ x, x ∈ outerSources U R C s ↔ x ∈ CapSystem.sources t U R C := fun x => by
    change (x ∈ U ∧ x ∉ R ∧ x ∉ C ∧ s (Sum.inl (Sum.inl 2)) • x ∉ C) ↔ _
    rw [h2]
    rfl
  have h1' : ∀ x : X, (s (Sum.inl (Sum.inl 1)))⁻¹ • x = (rotB J)⁻¹ • x := fun x => by
    rw [inv_smul_eq_iff, h1, smul_inv_smul]
  have h0' : ∀ x : X, (s (Sum.inl (Sum.inl 0)))⁻¹ • x = x := fun x => by rw [inv_smul_eq_iff, h0]
  have h2' : ∀ x : X, (s (Sum.inl (Sum.inl 2)))⁻¹ • x = t.symm x := fun x => by
    rw [inv_smul_eq_iff, h2, Equiv.apply_symm_apply]
  have hr' : ∀ (p : J × Fin 3) (x : X), (s (Sum.inl (Sum.inr p)))⁻¹ • x = (rot p.1 p.2)⁻¹ • x := fun p x => by
    rw [inv_smul_eq_iff, hr, smul_inv_smul]
  have hsome : Function.Injective fun q : J × X => ((some q.1, q.2) : Option J × X) := fun q q' e => by
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    exact Prod.ext e.1 e.2
  have hnone : Function.Injective fun x : X => ((none, x) : Option J × X) := fun x x' e => (Prod.ext_iff.1 e).2
  constructor
  · intro E Y hE hY
    let Y' : Finset (J × X) := Y.preimage (fun q => (some q.1, q.2)) hsome.injOn
    have h3 := two_mul_card_sources (X₀ := {x | x ∈ U ∧ x ∉ C})
      (fun g x hx => ⟨h.inv_U g x hx.1, fun h4 => hx.2 ((h.inv_C' g x).1 h4)⟩) (fun x hx => h.cyc x hx.1 hx.2)
      (E := E) (fun x hx => ⟨(hE x hx).1, (hE x hx).2.2.1⟩) (Y := Y') fun x hx j i => by
        rw [Finset.mem_preimage]
        have h4 := hY x hx (Sum.inr (j, i))
        rw [hr] at h4
        refine h4 ⟨h.inv_U _ _ (hE x hx).1, fun h5 => (hE x hx).2.2.1 ((h.inv_C' _ _).1 h5), fun h5 => ?_⟩
        exact absurd h5 (Option.some_ne_none _)
    have h4 : Y'.card ≤ Y.card := Finset.card_le_card_of_injOn (fun q => ((some q.1, q.2) : Option J × X))
      (fun q hq => by simpa [Y'] using hq) hsome.injOn
    have h5 : (2 * E.card : ℝ) ≤ Y.card := by exact_mod_cast h3.trans h4
    have h6 : (1 / (1200 * L) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h7 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    nlinarith
  · intro F Y hF hY
    let F₀ : Finset X := F.preimage (fun x => (none, x)) hnone.injOn
    let F₁ : Finset (J × X) := F.preimage (fun q => (some q.1, q.2)) hsome.injOn
    have h3 : F.card ≤ F₀.card + F₁.card := by
      have h4 : F ⊆ F₀.image (fun x => ((none, x) : Option J × X)) ∪
          F₁.image fun q => ((some q.1, q.2) : Option J × X) := by
        rintro ⟨o, x⟩ hq
        rcases o with _ | j
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_preimage.2 hq, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, x), Finset.mem_preimage.2 hq, rfl⟩)
      exact (Finset.card_le_card h4).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    have h4 := h.card_targets (F₀ := F₀) (F₁ := F₁) (Y₀ := Y) (fun y hy => by
        obtain ⟨u1, u2, u3⟩ := hF _ (Finset.mem_preimage.1 hy)
        exact ⟨u1, u3 rfl, u2⟩) (fun q hq => by
        obtain ⟨u1, u2, _⟩ := hF _ (Finset.mem_preimage.1 hq)
        exact ⟨u1, u2⟩)
      (fun y hy hs => by
        have h5 := hY _ (Finset.mem_preimage.1 hy) (Sum.inl 0) rfl
        rw [h0'] at h5
        exact h5 ((hsrc y).2 hs))
      (fun y hy hs => by
        have h5 := hY _ (Finset.mem_preimage.1 hy) (Sum.inl 1) rfl
        rw [h1'] at h5
        exact h5 ((hsrc _).2 hs))
      (fun y hy hs => by
        have h5 := hY _ (Finset.mem_preimage.1 hy) (Sum.inl 2) rfl
        rw [h2'] at h5
        exact h5 ((hsrc _).2 hs))
      (fun q hq i hs => by
        have h5 := hY _ (Finset.mem_preimage.1 hq) (Sum.inr (q.1, i)) rfl
        rw [hr'] at h5
        exact h5 ((hsrc _).2 hs))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h4
    exact_mod_cast h3

end Outer

/-- **Sufficient conditions for a solution, for any group action.** -/
theorem Parts.exists_solution {Γ Z J : Type*} [Group Γ] [MulAction Γ Z] [DecidableEq J] [Finite J] {j₀ : J}
    {U R C C' : Set Z} {H : {j : J // j ≠ j₀} → Set Z} {s : Label J j₀ → Γ} (h : Parts U R C C' H s) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η')
    (h₁ : Expands (outerSources U R C s) (outerTargets U R C) (fun i => labelRow j₀ (Sum.inl i))
      (fun i => s (Sum.inl i)) (1 + η))
    (h₂ : Expands (innerSources C C' H) (fun _ : J => C \ C') Prod.fst (fun p => s (Sum.inl (Sum.inr p))) (1 + η')) :
    ∃ P, IsSolution U (labelRow j₀) s P := by
  obtain ⟨P₁, hP₁⟩ := ordinaryHall (h₁.mono (by linarith))
  obtain ⟨P₂, hP₂⟩ := ordinaryHall (h₂.mono (by linarith))
  exact ⟨_, h.isSolution hP₁ hP₂⟩

/-- **The same with clopen pieces** on a countable space. -/
theorem Parts.exists_clopen_solution {Γ Z J : Type*} [Group Γ] [MulAction Γ Z] [TopologicalSpace Z]
    [ContinuousConstSMul Γ Z] [T2Space Z] [RegularSpace Z] [Countable Z] [DecidableEq J] [Finite J] {j₀ : J}
    {U R C C' : Set Z} {H : {j : J // j ≠ j₀} → Set Z} {s : Label J j₀ → Γ} (h : Parts U R C C' H s) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η')
    (h₁ : Expands (outerSources U R C s) (outerTargets U R C) (fun i => labelRow j₀ (Sum.inl i))
      (fun i => s (Sum.inl i)) (1 + η))
    (h₂ : Expands (innerSources C C' H) (fun _ : J => C \ C') Prod.fst (fun p => s (Sum.inl (Sum.inr p))) (1 + η'))
    (hU : IsClopen U) (hR : IsClopen R) (hC : IsClopen C) (hC' : IsClopen C') (hH : ∀ j, IsClopen (H j)) :
    ∃ P, IsSolution U (labelRow j₀) s P ∧ ∀ i, IsClopen (P i) := by
  have hcount : Countable J := Finite.to_countable
  have hexH : IsClopen {x | ∃ j, x ∈ H j} := by
    have e : {x | ∃ j, x ∈ H j} = ⋃ j, H j := by
      ext x
      simp
    rw [e]
    exact isClopen_iUnion_of_finite hH
  have hS : IsClopen (outerSources U R C s) :=
    hU.inter (hR.compl.inter (hC.compl.inter (hC.preimage (continuous_const_smul (s (Sum.inl (Sum.inl 2))))).compl))
  have hT : ∀ o : Option J, IsClopen (outerTargets U R C o) := by
    intro o
    change IsClopen (U ∩ (Cᶜ ∩ {x : Z | o = none → x ∉ R}))
    refine hU.inter (hC.compl.inter ?_)
    by_cases ho : o = none
    · have e : {x : Z | o = none → x ∉ R} = Rᶜ := by
        ext x
        simp [ho]
      rw [e]
      exact hR.compl
    · have e : {x : Z | o = none → x ∉ R} = Set.univ := by
        ext x
        simp [ho]
      rw [e]
      exact isClopen_univ
  obtain ⟨P₁, hP₁, hc₁⟩ := clopenHall hS hT hη h₁
  obtain ⟨P₂, hP₂, hc₂⟩ := clopenHall ((hC.diff hC').diff hexH) (fun _ => hC.diff hC') hη' h₂
  exact ⟨_, h.isSolution hP₁ hP₂, isClopen_assembled hR hC hC' hH hc₁ hc₂⟩

end Paper4
