import Paper1.Corollary93
import Paper1.Syllables
import Mathlib.GroupTheory.FreeGroup.Orbit

/-!
# Paper 1: two pieces for each copy (Section 9.3, Example)

If a group contains a free group on two letters, then `2m` pieces make `m ≥ 2` copies of it, and fewer
pieces do not suffice.

The elements `a^j b a^(-j)` are free letters `s_j`. The identity moves to copy `j` the words that begin with
`s_j⁻¹`, and for the first letter also its powers. The element `s_j⁻¹` moves to copy `j` the other words that
begin with `s_j`. The proof that the letters are free is in `Paper1/Syllables.lean`.
-/

namespace Paper1

open FreeGroup

/-! ### First letters -/

section Words

variable {κ : Type*} [DecidableEq κ]

/-- Every element of a free group except the identity has a first letter. -/
theorem exists_startsWith {g : FreeGroup κ} (hg : g ≠ 1) : ∃ w, g ∈ startsWith w := by
  have h1 : g.toWord ≠ [] := fun h => hg (toWord_eq_nil_iff.1 h)
  obtain ⟨w, l, hl⟩ := List.exists_cons_of_ne_nil h1
  exact ⟨w, by simp [startsWith, hl]⟩

/-- The first letter is unique. -/
theorem startsWith_unique {g : FreeGroup κ} {w w' : κ × Bool} (h : g ∈ startsWith w)
    (h' : g ∈ startsWith w') : w = w' := Option.some.inj (h.symm.trans h')

/-- If the first letter of `w g` is `w`, then `g` does not start with the inverse of `w`. -/
theorem notMem_startsWith_of_mk_mul {w : κ × Bool} {g : FreeGroup κ}
    (h : mk [w] * g ∈ startsWith w) : g ∉ startsWith (w.1, !w.2) := by
  obtain ⟨l, hl⟩ : ∃ l, (mk [w] * g).toWord = w :: l := by
    have h1 : (mk [w] * g).toWord[0]? = some w := h
    cases hc : (mk [w] * g).toWord with
    | nil =>
      rw [hc] at h1
      simp at h1
    | cons a l =>
      rw [hc] at h1
      exact ⟨l, by simpa using h1⟩
  have hred : IsReduced (w :: l) := hl ▸ isReduced_toWord
  have h3 : g = mk l := by
    have h2 : mk [w] * g = mk [w] * mk l := by
      rw [← mk_toWord (x := mk [w] * g), hl, mul_mk]
      rfl
    exact mul_left_cancel h2
  intro h4
  have h5 : g.toWord = l := by
    rw [h3, toWord_mk]
    exact IsReduced.reduce_eq (List.IsChain.tail hred)
  have h6 : l[0]? = some (w.1, !w.2) := by
    rw [← h5]
    exact h4
  cases l with
  | nil => simp at h6
  | cons a l =>
    have h7 : a = (w.1, !w.2) := by simpa using h6
    have h8 := (isReduced_cons_cons.1 hred).1
    rw [h7] at h8
    have h9 : w.2 = !w.2 := h8 rfl
    cases hw : w.2 <;> rw [hw] at h9 <;> simp at h9

theorem of_mul_mem_startsWith_iff {j : κ} {g : FreeGroup κ} :
    of j * g ∈ startsWith (j, true) ↔ g ∉ startsWith (j, false) :=
  ⟨fun h => notMem_startsWith_of_mk_mul (w := (j, true)) h,
    fun h => startsWith_mk_mul (w := (j, true)) g h⟩

/-- A positive power of a generator starts with this generator. -/
theorem pow_succ_mem_startsWith (a : κ) (k : ℕ) : of a ^ (k + 1) ∈ startsWith (a, true) := by
  induction k with
  | zero => simp [startsWith]
  | succ k ih =>
    rw [pow_succ']
    exact of_mul_mem_startsWith_iff.2 fun h => by
      have h1 := startsWith_unique ih h
      simp at h1

/-- A nonnegative power of a generator does not start with an inverse generator. -/
theorem pow_notMem_startsWith (a j : κ) (k : ℕ) : of a ^ k ∉ startsWith (j, false) := by
  intro h
  cases k with
  | zero => exact startsWith.ne_one _ h (pow_zero _)
  | succ k =>
    have h1 := startsWith_unique (pow_succ_mem_startsWith a k) h
    simp at h1

/-! ### The pieces in a free group -/

/-- The moves: a word is moved by the identity, or by the inverse of a generator. -/
def rayMove : κ × Bool → FreeGroup κ
  | (j, true) => (of j)⁻¹
  | (_, false) => 1

/-- The pieces. The edge `{g, s_j g}` is chosen by `s_j g` if `s_j g` starts with `s_j` and is not on the
ray of the powers of `a`. Otherwise it is chosen by `g`. -/
def rayPiece (a : κ) : κ × Bool → Set (FreeGroup κ)
  | (j, true) => {g | g ∈ startsWith (j, true) ∧ ∀ k : ℕ, g ≠ of a ^ k}
  | (j, false) => {g | g ∈ startsWith (j, false) ∨ j = a ∧ ∃ k : ℕ, g = of a ^ k}

/-- Exactly one endpoint of the edge `{g, s_j g}` chooses it. -/
theorem of_mul_mem_rayPiece_iff (a j : κ) (g : FreeGroup κ) :
    of j * g ∈ rayPiece a (j, true) ↔ g ∉ rayPiece a (j, false) := by
  have h1 : of j * g ∈ startsWith (j, true) →
      ((∃ k : ℕ, of j * g = of a ^ k) ↔ j = a ∧ ∃ k : ℕ, g = of a ^ k) := by
    intro h
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact absurd (hk.trans (pow_zero _)) (startsWith.ne_one _ h)
      | succ k =>
        have h2 := pow_succ_mem_startsWith a k
        rw [← hk] at h2
        have h3 : j = a := congrArg Prod.fst (startsWith_unique h h2)
        subst h3
        exact ⟨rfl, k, mul_left_cancel (hk.trans (pow_succ' _ _))⟩
    · rintro ⟨rfl, k, rfl⟩
      exact ⟨k + 1, (pow_succ' _ _).symm⟩
  constructor
  · rintro ⟨h2, h3⟩ (h4 | h4)
    · exact of_mul_mem_startsWith_iff.1 h2 h4
    · obtain ⟨k, hk⟩ := (h1 h2).2 h4
      exact h3 k hk
  · intro h2
    have h3 : of j * g ∈ startsWith (j, true) :=
      of_mul_mem_startsWith_iff.2 fun h => h2 (Or.inl h)
    exact ⟨h3, fun k hk => h2 (Or.inr ((h1 h3).1 ⟨k, hk⟩))⟩

/-- **Two pieces for each letter make copies of the free group.** -/
theorem isCopies_rayPiece (a : κ) :
    IsCopies (Z := FreeGroup κ) rayMove (Prod.fst : κ × Bool → κ) (rayPiece a) where
  source g := by
    by_cases hg : ∃ k : ℕ, g = of a ^ k
    · refine ⟨(a, false), Or.inr ⟨rfl, hg⟩, ?_⟩
      obtain ⟨k, rfl⟩ := hg
      rintro ⟨j, _ | _⟩ hj
      · rcases hj with hj | ⟨rfl, _⟩
        · exact absurd hj (pow_notMem_startsWith a j k)
        · rfl
      · exact absurd rfl (hj.2 k)
    · have h1 : g ≠ 1 := fun h => hg ⟨0, by rw [h, pow_zero]⟩
      obtain ⟨⟨j, b⟩, hw⟩ := exists_startsWith h1
      refine ⟨(j, b), ?_, ?_⟩
      · cases b
        · exact Or.inl hw
        · exact ⟨hw, fun k hk => hg ⟨k, hk⟩⟩
      · rintro ⟨j', _ | _⟩ hj
        · rcases hj with hj | ⟨_, hj⟩
          · exact startsWith_unique hj hw
          · exact absurd hj hg
        · exact startsWith_unique hj.1 hw
  target j g := by
    have h1 : g ∈ (fun x => rayMove (j, false) • x) '' rayPiece a (j, false) ↔
        g ∈ rayPiece a (j, false) := by
      rw [mem_translate]
      simp only [rayMove, inv_one, one_smul]
    have h2 : g ∈ (fun x => rayMove (j, true) • x) '' rayPiece a (j, true) ↔
        g ∉ rayPiece a (j, false) := by
      rw [mem_translate, ← of_mul_mem_rayPiece_iff]
      simp only [rayMove, inv_inv, smul_eq_mul]
    by_cases h : g ∈ rayPiece a (j, false)
    · refine ⟨(j, false), ⟨rfl, h1.2 h⟩, ?_⟩
      rintro ⟨_, _ | _⟩ ⟨rfl, hb⟩
      · rfl
      · exact absurd h (h2.1 hb)
    · refine ⟨(j, true), ⟨rfl, h2.2 h⟩, ?_⟩
      rintro ⟨_, _ | _⟩ ⟨rfl, hb⟩
      · exact absurd (h1.1 hb) h
      · rfl

end Words

/-! ### Groups that contain a free group -/

/-- An injective homomorphism has an equivariant map in the other direction. It reads off the coordinates
in each coset. -/
theorem exists_equivariant_map {F Γ : Type*} [Group F] [Group Γ] {φ : F →* Γ}
    (hφ : Function.Injective φ) : ∃ f : Γ → F, ∀ u x, f (φ u * x) = u * f x := by
  let r : Γ → Γ := fun x => (Quotient.mk (QuotientGroup.rightRel φ.range) x).out
  have h1 : ∀ x, ∃ u, φ u = x * (r x)⁻¹ := fun x => MonoidHom.mem_range.1
    (QuotientGroup.rightRel_apply.1 (Quotient.exact
      (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel φ.range) x))))
  have h2 : ∀ u x, r (φ u * x) = r x := fun u x =>
    congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨u⁻¹, by simp⟩))
  choose f hf using h1
  refine ⟨f, fun u x => hφ ?_⟩
  rw [hf, h2, _root_.map_mul, hf, mul_assoc]

/-- The elements `s_{j+1} = a^(j+1) b a^(-(j+1))` of the free group on `a` and `b`. -/
def conjugate (j : ℕ) : FreeGroup Bool := of true ^ (j + 1) * of false * (of true ^ (j + 1))⁻¹

/-- **The elements `a^j b a^(-j)`, `1 ≤ j ≤ m`, freely generate a subgroup** (Section 9.3, Example). -/
theorem injective_lift_conjugate (m : ℕ) :
    Function.Injective (FreeGroup.lift fun j : Fin m => conjugate j) := by
  have h : (FreeGroup.lift fun j : Fin m => conjugate j) =
      (freeGroupEquivCoprodI.symm.toMonoidHom.comp (conjugateHom m)).comp
        freeGroupEquivCoprodI.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    rw [FreeGroup.lift_apply_of]
    change conjugate j = freeGroupEquivCoprodI.symm (conjugateHom m (freeGroupEquivCoprodI (of j)))
    have hA : ∀ k, freeGroupEquivCoprodI.symm (inA (genPow k)) = of true ^ (k + 1) := fun k => by
      rw [freeGroupEquivCoprodI_symm_apply, inA, Monoid.CoprodI.lift_of, genPow, _root_.map_pow,
        FreeGroup.lift_apply_of]
    have hB : freeGroupEquivCoprodI.symm (inB (of ())) = of false := by
      rw [freeGroupEquivCoprodI_symm_apply, inB, Monoid.CoprodI.lift_of, FreeGroup.lift_apply_of]
    rw [freeGroupEquivCoprodI_apply, FreeGroup.lift_apply_of, conjugateHom_of, _root_.map_mul,
      _root_.map_mul, _root_.map_inv, hA, hB, conjugate]
  rw [h]
  exact (freeGroupEquivCoprodI.symm.injective.comp (injective_conjugateHom m)).comp
    freeGroupEquivCoprodI.injective

/-- **The example in Section 9.3.** If a group contains a free group on two letters, the least number of
pieces that make `m ≥ 2` copies of it is `2m`. In the notation of the paper, `t_m(Γ) = 2m`. -/
theorem pieceNumber_of_free {Γ : Type*} [Group Γ] {φ : FreeGroup Bool →* Γ}
    (hφ : Function.Injective φ) {m : ℕ} (hm : 2 ≤ m) :
    pieceNumber Γ (Set.univ : Set (Set Γ)) m = (2 * m : ℕ) := by
  refine le_antisymm ?_ (le_pieceNumber fun n h => Nat.cast_le.2 (h.two_mul_le hm))
  let ψ : FreeGroup (Fin m) →* Γ := φ.comp (FreeGroup.lift fun j : Fin m => conjugate j)
  have hψ : Function.Injective ψ := hφ.comp (injective_lift_conjugate m)
  obtain ⟨f, hf⟩ := exists_equivariant_map hψ
  have h1 := (isCopies_rayPiece (⟨0, by omega⟩ : Fin m)).comap ψ (f := f) hf
  have h2 := pieceNumber_le (𝒜 := Set.univ) trivial (fun _ _ _ _ => trivial) h1 fun _ => trivial
  have h3 : Nat.card (Fin m × Bool) = 2 * m := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  rwa [h3] at h2

/-- **The example for a generic action.** If the group contains a free group on two letters and the action
has the property in Theorem 9.1, then `m ≥ 2` copies of `X` need exactly `2m` clopen pieces. -/
theorem corollary93_free {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X] [IsCantor X]
    {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α) {φ : FreeGroup Bool →* Γ}
    (hφ : Function.Injective φ) {m : ℕ} (hm : 2 ≤ m) :
    pieceNumber Γ {E : Set α.Space | IsClopen E} m = (2 * m : ℕ) :=
  (corollary93_pieces h m).trans (pieceNumber_of_free hφ hm)

end Paper1
