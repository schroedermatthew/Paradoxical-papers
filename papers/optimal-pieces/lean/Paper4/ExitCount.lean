import Paper4.ResiduesFour

/-!
# Paper 4: few edges in dimension four

The central letters are units modulo the prime `p`, and the other letters are hyperbolic. Under finitely many conditions on the
residues finite graphs of the motions have hardly more edges than vertices (`HyperSystem.count`).
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Central

variable {C : Type*}

/-- A rotation about the center, as a permutation of the space. -/
noncomputable def centralPerm (q r : C → unitQ) (c : C) : Equiv.Perm 𝔽 := (two4Hom (q c, r c)).toEquiv

theorem lift_centralPerm (q r : C → unitQ) (h : FreeGroup C) :
    ∀ x, FreeGroup.lift (centralPerm q r) h x = two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) x := by
  have hinv : ∀ (p : unitQ × unitQ) (y : 𝔽), two4Hom p⁻¹ (two4Hom p y) = y := fun p y => by
    have h1 := congrArg (fun f : 𝔽 ≃ₗᵢ[ℝ] 𝔽 => f y) (_root_.map_mul two4Hom p⁻¹ p)
    simp only [inv_mul_cancel, _root_.map_one] at h1
    exact h1.symm
  induction h using FreeGroup.induction_on with
  | one =>
    intro x
    rw [_root_.map_one, _root_.map_one, _root_.map_one]
    exact (congrArg (fun f : 𝔽 ≃ₗᵢ[ℝ] 𝔽 => f x) (_root_.map_one two4Hom)).symm
  | of c =>
    intro x
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rfl
  | inv_of c ih =>
    intro x
    rw [_root_.map_inv, _root_.map_inv, _root_.map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    obtain ⟨y, rfl⟩ := (centralPerm q r c).surjective x
    rw [perm_inv_apply_self]
    exact (hinv (q c, r c) y).symm
  | mul a b iha ihb =>
    intro x
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, Equiv.Perm.mul_apply, iha, ihb]
    exact (congrArg (fun f : 𝔽 ≃ₗᵢ[ℝ] 𝔽 => f x)
      (_root_.map_mul two4Hom (FreeGroup.lift q a, FreeGroup.lift r a) (FreeGroup.lift q b, FreeGroup.lift r b))).symm

end Central

variable {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O} {hi : i₀ * i₀ = -1} {C B : Type*}

/-- **A hyperbolic system.** The words of the central letters reduce to invertible matrices `M` and `M'`. Each other letter is
hyperbolic in both directions with the roots `ρ` and the rows `w`. The rows that belong to short words are pairwise independent, and
no matrix solves three of the inhomogeneous equations. -/
structure HyperSystem (hi : i₀ * i₀ = -1) (q r : C → unitQ) (γ : B → 𝔽 ≃ 𝔽)
    (M M' : FreeGroup C → Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)) (ρ : B × Bool → IsLocalRing.ResidueField O)
    (w : B × Bool → Fin 2 → IsLocalRing.ResidueField O) (L : ℕ) : Prop where
  left : ∀ h, Red hi (qval (FreeGroup.lift q h)) (M h)
  right : ∀ h, Red hi (qval (FreeGroup.lift r h)) (M' h)
  letter : ∀ b, ExitLetter hi (γ b) (ρ (b, false)) (ρ (b, true)) (w (b, true)) ∧
    ExitLetter hi (γ b).symm (ρ (b, true)) (ρ (b, false)) (w (b, false))
  rows : ∀ h h' s s', FreeGroup.norm h < L → FreeGroup.norm h' < L → (h, s) ≠ (h', s') →
    dt (rowV (ρ s) ᵥ* M h) (rowV (ρ s') ᵥ* M h') ≠ 0
  triples : ∀ (h : Fin 3 → FreeGroup C) (s : Fin 3 → B × Bool), (∀ i, (h i).norm < L) → Function.Injective (fun i => (h i, s i)) →
    ∀ Z, ¬∀ i, (rowV (ρ (s i)) ᵥ* M (h i)) ᵥ* Z = w (s i) ᵥ* M' (h i)
  ne : ∀ s, w s ≠ 0

namespace HyperSystem

variable {q r : C → unitQ} {γ : B → 𝔽 ≃ 𝔽} {M M' : FreeGroup C → Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)}
  {ρ : B × Bool → IsLocalRing.ResidueField O} {w : B × Bool → Fin 2 → IsLocalRing.ResidueField O} {L : ℕ}
  (H : HyperSystem hi q r γ M M' ρ w L)
include H

theorem det_left (h : FreeGroup C) : (M h).det = 1 := (H.left h).det_one (normSq_qval _)

theorem det_right (h : FreeGroup C) : (M' h).det = 1 := (H.right h).det_one (normSq_qval _)

/-- Undo a word of central letters. -/
theorem undo {h : FreeGroup C} {z : 𝔽} {m : ℝ} {Z : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)}
    (hZ : Red hi (m • emb4 (two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) z)) Z) :
    Red hi (m • emb4 z) ((M h).adjugate * Z * M' h) ∧ M h * ((M h).adjugate * Z * M' h) = Z * M' h := by
  constructor
  · have h1 := (((H.left h).star).mul hZ).mul (H.right h)
    have h2 : star (qval (FreeGroup.lift q h)) * (m • emb4 (two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) z)) *
        qval (FreeGroup.lift r h) = m • emb4 z := by
      rw [show two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) z = two4 (FreeGroup.lift q h, FreeGroup.lift r h) z from rfl,
        emb4_two4, mul_smul_comm, smul_mul_assoc]
      congr 1
      calc star (qval (FreeGroup.lift q h)) * (qval (FreeGroup.lift q h) * emb4 z * star (qval (FreeGroup.lift r h))) *
          qval (FreeGroup.lift r h) = (star (qval (FreeGroup.lift q h)) * qval (FreeGroup.lift q h)) * emb4 z *
            (star (qval (FreeGroup.lift r h)) * qval (FreeGroup.lift r h)) := by simp only [mul_assoc]
        _ = emb4 z := by rw [star_qval_mul, star_qval_mul, one_mul, mul_one]
    rwa [h2] at h1
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, H.det_left, one_smul, Matrix.one_mul]

/-- An exit of the first kind after a word. -/
theorem exitOne_word {h : FreeGroup C} {z : 𝔽} {ρ₀ : IsLocalRing.ResidueField O}
    (hx : ExitOne hi ρ₀ (two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) z)) :
    ∃ m Z₀, O.valuation m < 1 ∧ Red hi (m • emb4 z) Z₀ ∧ Z₀ ≠ 0 ∧ (rowV ρ₀ ᵥ* M h) ᵥ* Z₀ = 0 := by
  obtain ⟨m, Z, hm, hZ, hne, h0⟩ := hx
  obtain ⟨h1, h2⟩ := H.undo hZ
  refine ⟨m, _, hm, h1, fun h3 => hne ?_, ?_⟩
  · rw [h3, Matrix.mul_zero] at h2
    have h4 : Z * M' h * (M' h).adjugate = 0 * (M' h).adjugate := by rw [h2]
    rwa [Matrix.mul_assoc, mul_adjugate, H.det_right, one_smul, Matrix.mul_one, Matrix.zero_mul] at h4
  · rw [vecMul_vecMul, h2, ← vecMul_vecMul, h0, zero_vecMul]

/-- An exit of the second kind after a word. -/
theorem exitTwo_word {h : FreeGroup C} {z : 𝔽} {ρ₀ : IsLocalRing.ResidueField O} {w₀ : Fin 2 → IsLocalRing.ResidueField O}
    (hx : ExitTwo hi ρ₀ w₀ (two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) z)) :
    ∃ Z₀, Red hi (emb4 z) Z₀ ∧ (rowV ρ₀ ᵥ* M h) ᵥ* Z₀ = w₀ ᵥ* M' h := by
  obtain ⟨Z, hZ, h0⟩ := hx
  obtain ⟨h1, h2⟩ := H.undo (m := 1) (by rwa [one_smul])
  rw [one_smul] at h1
  exact ⟨_, h1, by rw [vecMul_vecMul, h2, ← vecMul_vecMul, h0]⟩

/-- **Exits are rare in the trees of central letters.** -/
theorem fewExits {E₁ E₂ : Finset (𝔽 × (B × Bool))} (h1 : ∀ e ∈ E₁, ExitOne hi (ρ e.2) e.1)
    (h2 : ∀ e ∈ E₂, ExitTwo hi (ρ e.2) (w e.2) e.1) : FewExits (centralPerm q r) E₁ E₂ L where
  one z h h' b b' hh hh' he he' := by
    have h3 := h1 _ he
    have h4 := h1 _ he'
    rw [lift_centralPerm] at h3 h4
    obtain ⟨m, Z, -, hZ, hne, h5⟩ := H.exitOne_word h3
    obtain ⟨m', Z', -, hZ', hne', h6⟩ := H.exitOne_word h4
    obtain ⟨t, ht, rfl⟩ := red_parallel hZ hZ' hne hne'
    rw [vecMul_smul] at h6
    by_contra hcon
    exact hne (eq_zero_of_two_rows (H.rows h h' b b' hh hh' fun h7 => hcon (Prod.mk.inj h7)) h5
      ((smul_eq_zero.1 h6).resolve_left ht))
  two z h b hb hinj := by
    have key : ∀ i, ∃ Z₀, Red hi (emb4 z) Z₀ ∧ (rowV (ρ (b i)) ᵥ* M (h i)) ᵥ* Z₀ = w (b i) ᵥ* M' (h i) := fun i => by
      have h3 := h2 _ (hb i).2
      rw [lift_centralPerm] at h3
      exact H.exitTwo_word h3
    choose Z hZ hZ' using key
    refine H.triples h b (fun i => (hb i).1) hinj (Z 0) fun i => ?_
    rw [(hZ 0).unique (hZ i)]
    exact hZ' i
  mix z h b b' he he' := by
    have h3 := h2 _ he'
    rw [lift_centralPerm] at h3
    obtain ⟨Z, hZ, -⟩ := H.exitTwo_word h3
    exact (h1 _ he).not_red hZ

/-- **The edge count.** -/
theorem count (hk : (2 : IsLocalRing.ResidueField O) ≠ 0) (hL : 1 ≤ L)
    (hfix : ∀ h : FreeGroup C, h ≠ 1 → ∀ x : 𝔽, x ≠ 0 → two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) x ≠ x) (Y : Finset 𝔽)
    (K : Finset (𝔽 × (C ⊕ B))) (hc : ∀ x c, (x, Sum.inl c) ∈ K → x ≠ 0 ∧ x ∈ Y ∧ two4Hom (q c, r c) x ∈ Y)
    (hb : ∀ x b, (x, Sum.inr b) ∈ K → x ∈ Y ∧ γ b x ∈ Y) : L * K.card ≤ (L + 1) * Y.card := by
  let f : 𝔽 × C → 𝔽 × (C ⊕ B) := fun e => (e.1, Sum.inl e.2)
  let f' : 𝔽 × B → 𝔽 × (C ⊕ B) := fun e => (e.1, Sum.inr e.2)
  have hf : Function.Injective f := fun e e' h => Prod.ext (Prod.mk.inj h).1 (Sum.inl.inj (Prod.mk.inj h).2)
  have hf' : Function.Injective f' := fun e e' h => Prod.ext (Prod.mk.inj h).1 (Sum.inr.inj (Prod.mk.inj h).2)
  set Kc := K.preimage f hf.injOn with hKc
  set Kt := K.preimage f' hf'.injOn with hKt
  have h1 : K.card ≤ Kc.card + Kt.card := by
    have h2 : K ⊆ Kc.image f ∪ Kt.image f' := by
      rintro ⟨x, c | b⟩ he
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, c), Finset.mem_preimage.2 he, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, b), Finset.mem_preimage.2 he, rfl⟩)
    exact (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  -- the ends of the edges
  let P : 𝔽 × B → Prop := fun e => ExitTwo hi (ρ (e.2, true)) (w (e.2, true)) e.1 ∧
    ExitTwo hi (ρ (e.2, false)) (w (e.2, false)) (γ e.2 e.1)
  let Q : 𝔽 × B → Prop := fun e => ExitOne hi (ρ (e.2, true)) e.1
  have hcase : ∀ e : 𝔽 × B, P e ∨ Q e ∨ ExitOne hi (ρ (e.2, false)) (γ e.2 e.1) := fun e =>
    (H.letter e.2).1.exits hk (H.letter e.2).2 (fun x => (γ e.2).symm_apply_apply x) e.1
  let g₁ : 𝔽 × B → 𝔽 × (B × Bool) := fun e => (e.1, (e.2, true))
  let g₂ : 𝔽 × B → 𝔽 × (B × Bool) := fun e => (γ e.2 e.1, (e.2, false))
  have hg₁ : Function.Injective g₁ := fun e e' h => by
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    exact Prod.ext h2 (Prod.mk.inj h3).1
  have hg₂ : Function.Injective g₂ := fun e e' h => by
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    have h4 : e.2 = e'.2 := (Prod.mk.inj h3).1
    rw [h4] at h2
    exact Prod.ext ((γ e'.2).injective h2) h4
  have hdisj : ∀ s t : Finset (𝔽 × B), Disjoint (s.image g₁) (t.image g₂) := fun s t => by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨e', -, h2⟩ := Finset.mem_image.1 hz'
    have h3 := (Prod.mk.inj (Prod.mk.inj h2).2).2
    exact Bool.false_ne_true h3
  let T := Kt.filter P
  let U₁ := (Kt.filter fun e => ¬P e).filter Q
  let U₂ := (Kt.filter fun e => ¬P e).filter fun e => ¬Q e
  have hKt' : Kt.card = T.card + (U₁.card + U₂.card) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_filter_add_card_filter_not]
  let E₁ := U₁.image g₁ ∪ U₂.image g₂
  let E₂ := T.image g₁ ∪ T.image g₂
  have hE₁ : E₁.card = U₁.card + U₂.card := by
    rw [Finset.card_union_of_disjoint (hdisj _ _), Finset.card_image_of_injective _ hg₁, Finset.card_image_of_injective _ hg₂]
  have hE₂ : E₂.card = T.card + T.card := by
    rw [Finset.card_union_of_disjoint (hdisj _ _), Finset.card_image_of_injective _ hg₁, Finset.card_image_of_injective _ hg₂]
  have hmem : ∀ e ∈ Kt, e.1 ∈ Y ∧ γ e.2 e.1 ∈ Y := fun e he => by
    have h2 : f' e ∈ K := Finset.mem_preimage.1 he
    exact hb _ _ h2
  have hE₁' : ∀ e ∈ E₁, ExitOne hi (ρ e.2) e.1 ∧ e.1 ∈ Y := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he'
      exact ⟨h3, (hmem e' (Finset.mem_filter.1 h2).1).1⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he'
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
      exact ⟨((hcase e').resolve_left h5).resolve_left h3, (hmem e' h4).2⟩
  have hE₂' : ∀ e ∈ E₂, ExitTwo hi (ρ e.2) (w e.2) e.1 ∧ e.1 ∈ Y := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he'
      exact ⟨h3.1, (hmem e' h2).1⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he'
      exact ⟨h3.2, (hmem e' h2).2⟩
  have h3 := count_edges (g := centralPerm q r) (E₁ := E₁) (E₂ := E₂) hL _ (Y.erase 0) Kc le_rfl (fun e he => by
      have h9 : f e ∈ K := Finset.mem_preimage.1 he
      obtain ⟨h4, h5, h6⟩ := hc _ _ h9
      refine ⟨Finset.mem_erase.2 ⟨h4, h5⟩, Finset.mem_erase.2 ⟨fun h7 => h4 ?_, h6⟩⟩
      have h8 : two4Hom (q e.2, r e.2) e.1 = 0 := h7
      exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h8)
    (fun x hx h h4 => by
      by_contra h5
      rw [lift_centralPerm] at h4
      exact hfix h h5 x (Finset.mem_erase.1 hx).1 h4)
    (fun e he => Finset.mem_erase.2 ⟨fun h4 => not_exitOne_zero (h4 ▸ (hE₁' e he).1), (hE₁' e he).2⟩)
    (fun e he => Finset.mem_erase.2 ⟨fun h4 => not_exitTwo_zero (H.ne _) (h4 ▸ (hE₂' e he).1), (hE₂' e he).2⟩)
    (H.fewExits (fun e he => (hE₁' e he).1) fun e he => (hE₂' e he).1)
  have h4 : (Y.erase 0).card ≤ Y.card := Finset.card_erase_le
  rw [hE₁, hE₂] at h3
  have h5 : L * K.card ≤ L * (Kc.card + Kt.card) := Nat.mul_le_mul_left _ h1
  rw [hKt'] at h5
  have h6 : (L + 1) * (Y.erase 0).card ≤ (L + 1) * Y.card := Nat.mul_le_mul_left _ h4
  nlinarith

end HyperSystem

end Paper4
