import Paper4.CenterFour
import Paper4.FirstLetter

/-!
# Paper 4: the letters of a hyperbolic system at the center (Section 8.5, Lemma 10)

The letters of a hyperbolic system, after a change of scale, satisfy all conditions at the center.
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

theorem edge_mono {L N k y : ℕ} (h : L * k ≤ (L + 1) * y) (hN : N ≤ L) : N * k ≤ (N + 1) * y := by
  rcases le_total k y with h1 | h1
  · calc N * k ≤ N * y := Nat.mul_le_mul_left _ h1
      _ ≤ (N + 1) * y := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h2 : L * d ≤ y := by nlinarith
    have h3 : N * d ≤ y := (Nat.mul_le_mul_right _ hN).trans h2
    nlinarith

variable {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O} {hi : i₀ * i₀ = -1} {C B : Type*} {q r : C → unitQ}
  {γ : B → 𝔽 ≃ 𝔽} {M M' : FreeGroup C → Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)} {ρ : B × Bool → IsLocalRing.ResidueField O}
  {w : B × Bool → Fin 2 → IsLocalRing.ResidueField O} {L : ℕ}

/-- **The conditions at the center** for the letters `g (f z)`, which are the letters of the system in another scale. -/
theorem HyperSystem.spread (H : HyperSystem hi q r γ M M' ρ w L) (hk : (2 : IsLocalRing.ResidueField O) ≠ 0)
    (hfix : ∀ h : FreeGroup C, h ≠ 1 → ∀ x : 𝔽, x ≠ 0 → two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) x ≠ x) {Λ : Type*}
    (f : C ⊕ B ≃ Λ) {g : Λ → 𝔽 ≃ᵢ 𝔽} {t : ℝ} (ht : t ≠ 0) (hg : ∀ z x, g (f z) (t • x) = t • allPerm q r γ z x) {N n : ℕ}
    (hN : N ≤ L) (hn : n + n < L) : Spread g (fun l => (f.symm l).isRight = true) N n := by
  -- words in the two scales
  let φ : Λ × Bool → (C ⊕ B) × Bool := fun x => (f.symm x.1, x.2)
  have hφ : Function.Injective φ := fun x y h =>
    Prod.ext (f.symm.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hword : ∀ (W : List (Λ × Bool)) (x : 𝔽), FreeGroup.lift g (FreeGroup.mk W) (t • x) =
      t • FreeGroup.lift (allPerm q r γ) (FreeGroup.mk (W.map φ)) x := by
    intro W
    induction W with
    | nil =>
      intro x
      rfl
    | cons l W ih =>
      intro x
      rw [List.map_cons, HyperSystem.lift_cons]
      have h1 : FreeGroup.lift g (FreeGroup.mk (l :: W)) (t • x) = (cond l.2 (g l.1) (g l.1)⁻¹) (FreeGroup.lift g (FreeGroup.mk W) (t • x)) := by
        have h2 : FreeGroup.mk (l :: W) = FreeGroup.mk [l] * FreeGroup.mk W := by rw [FreeGroup.mul_mk]; rfl
        rw [h2, _root_.map_mul]
        change FreeGroup.lift g (FreeGroup.mk [l]) _ = _
        congr 1
      rw [h1, ih]
      obtain ⟨l, b⟩ := l
      obtain ⟨z, rfl⟩ := f.surjective l
      set y := FreeGroup.lift (allPerm q r γ) (FreeGroup.mk (W.map φ)) x
      cases b
      · change (g (f z))⁻¹ (t • y) = t • (allPerm q r γ (f.symm (f z)))⁻¹ y
        rw [Equiv.symm_apply_apply]
        have h3 := hg z ((allPerm q r γ z)⁻¹ y)
        rw [show allPerm q r γ z ((allPerm q r γ z)⁻¹ y) = y from Equiv.apply_symm_apply _ _] at h3
        rw [← h3]
        exact (g (f z)).symm_apply_apply _
      · change g (f z) (t • y) = t • allPerm q r γ (f.symm (f z)) y
        rw [Equiv.symm_apply_apply]
        exact hg z y
  have hzero : ∀ W : List (Λ × Bool), FreeGroup.lift g (FreeGroup.mk W) 0 =
      t • FreeGroup.lift (allPerm q r γ) (FreeGroup.mk (W.map φ)) 0 := fun W => by
    have h1 := hword W 0
    rwa [smul_zero] at h1
  have hred : ∀ W : List (Λ × Bool), FreeGroup.IsReduced W → FreeGroup.IsReduced (W.map φ) := by
    intro W hW
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact List.IsChain.imp (fun x y h h1 => h (f.symm.injective h1)) hW
  have hmem : ∀ W : List (Λ × Bool), (∃ x ∈ W, (f.symm x.1).isRight = true) → ∃ x ∈ W.map φ, x.1.isRight = true := by
    rintro W ⟨x, hx, h⟩
    exact ⟨φ x, List.mem_map_of_mem hx, h⟩
  have hcenter : ∀ W : List (Λ × Bool), FreeGroup.IsReduced W → W.length ≤ n → (∃ x ∈ W, (f.symm x.1).isRight = true) →
      FreeGroup.lift g (FreeGroup.mk W) 0 ≠ 0 := by
    intro W hW hl hB
    rw [hzero]
    exact smul_ne_zero ht (H.center_ne (n := n) (by omega) (hred W hW) (by rwa [List.length_map]) (hmem W hB))
  constructor
  · -- the number of edges
    intro Y K hK
    let u : 𝔽 → 𝔽 := fun x => t⁻¹ • x
    have hu : Function.Injective u := smul_right_injective _ (inv_ne_zero ht)
    let v : 𝔽 × Λ → 𝔽 × (C ⊕ B) := fun e => (u e.1, f.symm e.2)
    have hv : Function.Injective v := fun e e' h => Prod.ext (hu (Prod.mk.inj h).1) (f.symm.injective (Prod.mk.inj h).2)
    have hut : ∀ x, t • u x = x := fun x => smul_inv_smul₀ ht x
    have hmove : ∀ z x, u (g (f z) x) = allPerm q r γ z (u x) := fun z x => by
      have h1 := hg z (u x)
      rw [hut] at h1
      change t⁻¹ • g (f z) x = _
      rw [h1, inv_smul_smul₀ ht]
    have h1 := H.count hk (by omega) hfix (Y.image u) (K.image v) (fun x c hx => by
      obtain ⟨⟨x', l⟩, he, h2⟩ := Finset.mem_image.1 hx
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      obtain ⟨h5, h6, h7⟩ := hK _ he
      dsimp only at h3 h4 h5 h6 h7
      have h8 : l = f (Sum.inl c) := by rw [← h4, Equiv.apply_symm_apply]
      subst h3
      have h5' : x' ≠ 0 := h5 (by rw [h4]; simp)
      refine ⟨smul_ne_zero (inv_ne_zero ht) h5', Finset.mem_image_of_mem _ h6, ?_⟩
      have h9 := hmove (Sum.inl c) x'
      rw [← h8] at h9
      change allPerm q r γ (Sum.inl c) (u x') ∈ _
      rw [← h9]
      exact Finset.mem_image_of_mem _ h7) (fun x b hx => by
      obtain ⟨⟨x', l⟩, he, h2⟩ := Finset.mem_image.1 hx
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      obtain ⟨h5, h6, h7⟩ := hK _ he
      dsimp only at h3 h4 h5 h6 h7
      have h8 : l = f (Sum.inr b) := by rw [← h4, Equiv.apply_symm_apply]
      subst h3
      refine ⟨Finset.mem_image_of_mem _ h6, ?_⟩
      have h9 := hmove (Sum.inr b) x'
      rw [← h8] at h9
      change allPerm q r γ (Sum.inr b) (u x') ∈ _
      rw [← h9]
      exact Finset.mem_image_of_mem _ h7)
    rw [Finset.card_image_of_injective _ hu, Finset.card_image_of_injective _ hv] at h1
    exact edge_mono h1 hN
  · -- rotations about the center
    intro l hl
    obtain ⟨z, rfl⟩ := f.surjective l
    rw [Equiv.symm_apply_apply] at hl
    obtain c | b := z
    · have h1 := hg (Sum.inl c) 0
      rw [smul_zero] at h1
      rw [h1]
      change t • two4Hom (q c, r c) 0 = 0
      rw [_root_.map_zero, smul_zero]
    · exact absurd rfl hl
  · -- the first letter
    intro W W' hW hW' hl hl' hB hB' h
    rw [hzero, hzero] at h
    have h1 := H.first_letter hn (hred W hW) (by rwa [List.length_map]) (hmem W hB) (hred W' hW') (by rwa [List.length_map]) (hmem W' hB')
      (smul_right_injective _ ht h)
    rw [List.head?_map, List.head?_map] at h1
    exact Option.map_injective hφ h1
  · exact hcenter
  · -- words of rotations about the center
    intro W hW hne hB x hx h
    -- all letters are rotations about the center
    have h1 : ∀ W : List (Λ × Bool), (∀ x ∈ W, (f.symm x.1).isRight ≠ true) →
        ∃ T : List (C × Bool), W.map φ = T.map fun c => (Sum.inl c.1, c.2) := by
      intro W
      induction W with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons x W ih =>
        intro hx
        obtain ⟨T, hT⟩ := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
        have h2 := hx x List.mem_cons_self
        obtain ⟨c, hc⟩ : ∃ c, f.symm x.1 = Sum.inl c := by
          rcases h3 : f.symm x.1 with c | b
          · exact ⟨c, rfl⟩
          · rw [h3] at h2
            exact absurd rfl h2
        refine ⟨(c, x.2) :: T, ?_⟩
        rw [List.map_cons, List.map_cons, hT]
        exact congrArg (fun z => (z, x.2) :: _) hc
    obtain ⟨T, hT⟩ := h1 W hB
    have hT1 : FreeGroup.IsReduced T := by
      have h2 := hred W hW
      rw [hT, FreeGroup.IsReduced, List.isChain_map] at h2
      exact List.IsChain.imp (fun x y h h3 => h (congrArg Sum.inl h3)) h2
    have hT2 : FreeGroup.mk T ≠ 1 := by
      intro h2
      have h3 : FreeGroup.toWord (FreeGroup.mk T) = T := by rw [FreeGroup.toWord_mk, hT1.reduce_eq]
      rw [h2, FreeGroup.toWord_one] at h3
      refine hne ?_
      rw [← h3, List.map_nil] at hT
      exact List.map_eq_nil_iff.1 hT
    refine hfix _ hT2 (t⁻¹ • x) (smul_ne_zero (inv_ne_zero ht) hx) ?_
    have h2 := hword W (t⁻¹ • x)
    rw [smul_inv_smul₀ ht, h, hT] at h2
    have h3 : FreeGroup.mk (T.map fun c => ((Sum.inl c.1 : C ⊕ B), c.2)) = FreeGroup.map Sum.inl (FreeGroup.mk T) := by
      rw [FreeGroup.map.mk]
    have h4 : FreeGroup.lift (allPerm q r γ) (FreeGroup.map Sum.inl (FreeGroup.mk T)) = FreeGroup.lift (centralPerm q r) (FreeGroup.mk T) := by
      have h5 : (FreeGroup.lift (allPerm q r γ)).comp (FreeGroup.map Sum.inl) = FreeGroup.lift (centralPerm q r) :=
        FreeGroup.ext_hom _ _ fun c => by simp [allPerm]
      exact congrArg (fun ψ : FreeGroup C →* Equiv.Perm 𝔽 => ψ (FreeGroup.mk T)) h5
    rw [h3, h4, lift_centralPerm] at h2
    refine smul_right_injective _ ht ?_
    change t • _ = t • (t⁻¹ • x)
    rw [smul_inv_smul₀ ht]
    exact h2.symm

end Paper4
