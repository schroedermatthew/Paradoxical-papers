import Paper4.ExitCount

/-!
# Paper 4: the choice of the residues in dimension four (Section 8.6)

For a large prime `p` we choose roots and rows with entries in the prime field so that the rows of short words are pairwise
independent and no three of the inhomogeneous equations have a common solution (`exists_parameters`).
-/

namespace Paper4

open Matrix Polynomial
open scoped Classical

section Selection

/-- Choose one element for every index, off a small set, so that a symmetric relation holds between them. -/
theorem exists_choice {α S : Type*} [Fintype α] [Fintype S] (U : Finset α) (r : α → α → Prop) (hr : ∀ x y, r x y → r y x) {n₁ n₂ : ℕ}
    (hU : U.card ≤ n₁) (hB : ∀ x, (Finset.univ.filter fun y => ¬r x y).card ≤ n₂) (h : n₁ + Fintype.card S * n₂ < Fintype.card α) :
    ∃ f : S → α, (∀ s, f s ∉ U) ∧ ∀ s s', s ≠ s' → r (f s) (f s') := by
  have key : ∀ T : Finset S, ∃ f : S → α, (∀ s ∈ T, f s ∉ U) ∧ ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → r (f s) (f s') := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
      exact ⟨fun _ => x, by simp, by simp⟩
    | insert a T ha ih =>
      obtain ⟨f, h1, h2⟩ := ih
      obtain ⟨x, hx⟩ : ∃ x, x ∉ U ∪ T.biUnion fun s => Finset.univ.filter fun y => ¬r (f s) y := by
        by_contra hcon
        push Not at hcon
        have h3 : (U ∪ T.biUnion fun s => Finset.univ.filter fun y => ¬r (f s) y) = Finset.univ :=
          Finset.eq_univ_iff_forall.2 hcon
        have h4 := congrArg Finset.card h3
        rw [Finset.card_univ] at h4
        have h5 := Finset.card_union_le U (T.biUnion fun s => Finset.univ.filter fun y => ¬r (f s) y)
        have h6 := Finset.card_biUnion_le_card_mul T (fun s => Finset.univ.filter fun y => ¬r (f s) y) n₂ fun s _ => hB (f s)
        have h7 : T.card * n₂ ≤ Fintype.card S * n₂ := Nat.mul_le_mul_right _ (Finset.card_le_univ T)
        omega
      rw [Finset.mem_union, not_or, Finset.mem_biUnion] at hx
      push Not at hx
      have h3 : ∀ s ∈ T, r (f s) x := fun s hs => by
        have h4 := hx.2 s hs
        rw [Finset.mem_filter] at h4
        push Not at h4
        exact h4 (Finset.mem_univ _)
      have h5 : ∀ s ∈ T, Function.update f a x s = f s := fun s hs =>
        Function.update_of_ne (fun h6 : s = a => ha (h6 ▸ hs)) _ _
      refine ⟨Function.update f a x, fun s hs => ?_, fun s hs s' hs' hne => ?_⟩
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · rw [Function.update_self]
          exact hx.1
        · rw [h5 s hs]
          exact h1 s hs
      · rcases Finset.mem_insert.1 hs with h6 | h6 <;> rcases Finset.mem_insert.1 hs' with h7 | h7
        · exact absurd (h6.trans h7.symm) hne
        · rw [h6, Function.update_self, h5 s' h7]
          exact hr _ _ (h3 s' h7)
        · rw [h7, Function.update_self, h5 s h6]
          exact h3 s h6
        · rw [h5 s h6, h5 s' h7]
          exact h2 s h6 s' h7 hne
  obtain ⟨f, h1, h2⟩ := key Finset.univ
  exact ⟨f, fun s => h1 s (Finset.mem_univ s), fun s s' => h2 s (Finset.mem_univ s) s' (Finset.mem_univ s')⟩

end Selection

variable {k F : Type*} [Field k] [Field F] [Fintype F] (j : F →+* k)

/-- A quadratic equation has at most two solutions in the subfield `F`. -/
theorem card_quadratic_le {a b c : k} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun x : F => a * j x ^ 2 + b * j x + c = 0).card ≤ 2 := by
  set P : k[X] := C a * X ^ 2 + C b * X + C c with hP
  have h0 : P ≠ 0 := by
    intro h1
    have c0 : P.coeff 0 = c := by simp [hP]
    have c1 : P.coeff 1 = b := by simp [hP, coeff_C]
    have c2 : P.coeff 2 = a := by simp [hP]
    rw [h1, coeff_zero] at c0 c1 c2
    rcases h with h | h | h
    exacts [h c2.symm, h c1.symm, h c0.symm]
  have h1 : P.natDegree ≤ 2 := natDegree_quadratic_le
  calc (Finset.univ.filter fun x : F => a * j x ^ 2 + b * j x + c = 0).card ≤ P.roots.toFinset.card :=
        Finset.card_le_card_of_injOn j (fun x hx => by
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def]
          simpa [hP] using (Finset.mem_filter.1 hx).2) j.injective.injOn
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := P.card_roots'
    _ ≤ 2 := h1

/-- A linear equation has at most one solution in the subfield `F`. -/
theorem card_linear_le {b c : k} (h : b ≠ 0 ∨ c ≠ 0) : (Finset.univ.filter fun x : F => b * j x + c = 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := (Finset.mem_filter.1 hy).2
  have h3 : b * (j x - j y) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [h4, zero_mul, zero_add] at h1
    exact absurd h1 (h.resolve_left (not_not.2 h4))
  · exact j.injective (sub_eq_zero.1 h4)

/-- Finitely many linear maps that are not zero have a common point where none vanishes, if the field is large enough. -/
theorem exists_nonvanishing {V W J : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module k W] [Fintype J] (Φ : J → V → W)
    (hΦ : ∀ i v w (t : F), Φ i (v + t • w) = Φ i v + j t • Φ i w) (h : ∀ i, ∃ v, Φ i v ≠ 0) (hc : Fintype.card J < Fintype.card F) :
    ∃ v, ∀ i, Φ i v ≠ 0 := by
  have key : ∀ T : Finset J, ∃ v, ∀ i ∈ T, Φ i v ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a T ha ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := h a
      -- for each index at most one factor is bad
      have hbad : ∀ i ∈ insert a T, (Finset.univ.filter fun t : F => Φ i (v + t • w) = 0).card ≤ 1 := by
        intro i hi
        refine Finset.card_le_one.2 fun t ht t' ht' => ?_
        have h1 := (Finset.mem_filter.1 ht).2
        have h2 := (Finset.mem_filter.1 ht').2
        rw [hΦ] at h1 h2
        by_contra hne
        have h3 : (j t - j t') • Φ i w = 0 := by
          rw [sub_smul]
          have h4 : j t • Φ i w = j t' • Φ i w := add_left_cancel (h1.trans h2.symm)
          rw [h4, sub_self]
        have h5 : Φ i w = 0 := (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun h6 => hne (j.injective h6))
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hw h5
        · rw [h5, smul_zero, add_zero] at h1
          exact hv i hi h1
      obtain ⟨t, ht⟩ : ∃ t : F, t ∉ (insert a T).biUnion fun i => Finset.univ.filter fun t : F => Φ i (v + t • w) = 0 := by
        by_contra hcon
        push Not at hcon
        have h3 := Finset.eq_univ_iff_forall.2 hcon
        have h4 := congrArg Finset.card h3
        rw [Finset.card_univ] at h4
        have h6 := Finset.card_biUnion_le_card_mul (insert a T) _ 1 hbad
        have h7 : (insert a T).card ≤ Fintype.card J := Finset.card_le_univ _
        omega
      refine ⟨v + t • w, fun i hi h1 => ht (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩)⟩
  obtain ⟨v, hv⟩ := key Finset.univ
  exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩

section Pairing

/-- The polar form of the determinant: the trace of `M` times the adjugate of `N`. -/
def pr (M N : Matrix (Fin 2) (Fin 2) k) : k := M 0 0 * N 1 1 + M 1 1 * N 0 0 - M 0 1 * N 1 0 - M 1 0 * N 0 1

theorem dt_rows (M N : Matrix (Fin 2) (Fin 2) k) (ρ : k) : dt (rowV ρ ᵥ* M) (rowV ρ ᵥ* N) =
    (M 0 0 * N 0 1 - M 0 1 * N 0 0) * ρ ^ 2 + (M 0 1 * N 1 0 + M 1 1 * N 0 0 - M 0 0 * N 1 1 - M 1 0 * N 0 1) * ρ +
      (M 1 0 * N 1 1 - M 1 1 * N 1 0) := by
  rw [vecMul_two, vecMul_two, dt, rowV]
  simp
  ring

theorem dt_rows' (M N : Matrix (Fin 2) (Fin 2) k) (ρ ρ' : k) : dt (rowV ρ ᵥ* M) (rowV ρ' ᵥ* N) =
    ((ρ * M 0 0 - M 1 0) * N 0 1 - (ρ * M 0 1 - M 1 1) * N 0 0) * ρ' +
      ((ρ * M 0 1 - M 1 1) * N 1 0 - (ρ * M 0 0 - M 1 0) * N 1 1) := by
  rw [vecMul_two, vecMul_two, dt, rowV, rowV]
  simp
  ring

theorem coeffs_ne_zero {M N : Matrix (Fin 2) (Fin 2) k} (hM : M.det = 1) (hN : N.det = 1) (h : pr M N ^ 2 ≠ 4) :
    M 0 0 * N 0 1 - M 0 1 * N 0 0 ≠ 0 ∨ M 0 1 * N 1 0 + M 1 1 * N 0 0 - M 0 0 * N 1 1 - M 1 0 * N 0 1 ≠ 0 ∨
      M 1 0 * N 1 1 - M 1 1 * N 1 0 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  rw [det_fin_two] at hM hN
  refine h ?_
  rw [pr]
  linear_combination (M 0 1 * N 1 0 + M 1 1 * N 0 0 - M 0 0 * N 1 1 - M 1 0 * N 0 1) * h2 -
    4 * (M 1 0 * N 1 1 - M 1 1 * N 1 0) * h1 + 4 * (N 0 0 * N 1 1 - N 0 1 * N 1 0) * hM + 4 * hN

theorem coeffs_ne_zero' {M N : Matrix (Fin 2) (Fin 2) k} (hM : M.det = 1) (hN : N.det = 1) (ρ : k) :
    (ρ * M 0 0 - M 1 0) * N 0 1 - (ρ * M 0 1 - M 1 1) * N 0 0 ≠ 0 ∨
      (ρ * M 0 1 - M 1 1) * N 1 0 - (ρ * M 0 0 - M 1 0) * N 1 1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [det_fin_two] at hM hN
  have e0 : ρ * M 0 0 - M 1 0 = 0 := by linear_combination (-(ρ * M 0 0 - M 1 0)) * hN - N 1 0 * h1 - N 0 0 * h2
  have e1 : ρ * M 0 1 - M 1 1 = 0 := by linear_combination (-(ρ * M 0 1 - M 1 1)) * hN - N 1 1 * h1 - N 0 1 * h2
  have e2 : (1 : k) = 0 := by linear_combination (-1 : k) * hM + M 0 1 * e0 - M 0 0 * e1
  exact one_ne_zero e2

/-- Two matrices of determinant one with a proper polar form are linearly independent. -/
theorem eq_zero_of_comb {M N : Matrix (Fin 2) (Fin 2) k} (hM : M.det = 1) (hN : N.det = 1) (h : pr M N ^ 2 ≠ 4) {α β : k}
    (h0 : α • M + β • N = 0) : α = 0 ∧ β = 0 := by
  have e : ∀ a b, α * M a b + β * N a b = 0 := fun a b => by simpa using congrFun (congrFun h0 a) b
  rw [det_fin_two] at hM hN
  have h1 : α ^ 2 = β ^ 2 := by
    linear_combination (-(α ^ 2)) * hM + β ^ 2 * hN + (α * M 1 1) * e 0 0 - (β * N 0 0) * e 1 1 - (α * M 1 0) * e 0 1 +
      (β * N 0 1) * e 1 0
  have h2 : α * pr M N + 2 * β = 0 := by
    rw [pr]
    linear_combination N 1 1 * e 0 0 + N 0 0 * e 1 1 - N 1 0 * e 0 1 - N 0 1 * e 1 0 - 2 * β * hN
  have h3 : α ^ 2 * (pr M N ^ 2 - 4) = 0 := by linear_combination (α * pr M N - 2 * β) * h2 - 4 * h1
  have hα : α = 0 := by
    have h4 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h)
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  rw [hα] at h1
  exact ⟨hα, pow_eq_zero_iff two_ne_zero |>.1 (by rw [← h1]; ring)⟩

/-- **The relation between three rows and the relation between three matrices do not agree at two roots.** -/
theorem triple_unique {M N : Fin 3 → Matrix (Fin 2) (Fin 2) k} (hM : ∀ i, (M i).det = 1) (hN : ∀ i, (N i).det = 1)
    (hb : pr (N 0) (N 1) ^ 2 ≠ 4) (hc : pr (M 0) (M 1) ≠ pr (N 0) (N 1)) {ρ ρ' : k} (hρ : ρ ≠ ρ') {d d' : Fin 3 → k}
    (h0 : d 0 ≠ 0) (h1 : d 1 ≠ 0) (h2' : d' 2 ≠ 0)
    (hd : ∑ i, d i • (rowV ρ ᵥ* M i) = 0) (hd' : ∑ i, d' i • (rowV ρ' ᵥ* M i) = 0) (he : ∑ i, d i • N i = 0)
    (he' : ∑ i, d' i • N i = 0) : False := by
  rw [Fin.sum_univ_three] at hd hd' he he'
  -- the two relations are proportional
  have h3 : (d' 2 * d 0 - d 2 * d' 0) • N 0 + (d' 2 * d 1 - d 2 * d' 1) • N 1 = 0 := by
    have h4 : d' 2 • (d 0 • N 0 + d 1 • N 1 + d 2 • N 2) - d 2 • (d' 0 • N 0 + d' 1 • N 1 + d' 2 • N 2) = 0 := by
      rw [he, he', smul_zero, smul_zero, sub_zero]
    rw [← h4]
    simp only [smul_add, smul_smul, sub_smul, mul_comm (d 2) (d' 2)]
    abel
  obtain ⟨h4, h5⟩ := eq_zero_of_comb (hN 0) (hN 1) hb h3
  -- the relation for the matrices `M`
  set D := d 0 • M 0 + d 1 • M 1 + d 2 • M 2 with hD
  have h6 : rowV ρ ᵥ* D = 0 := by rw [← hd, hD, vecMul_add, vecMul_add, vecMul_smul, vecMul_smul, vecMul_smul]
  have h7 : d 2 • (d' 0 • (rowV ρ' ᵥ* M 0) + d' 1 • (rowV ρ' ᵥ* M 1) + d' 2 • (rowV ρ' ᵥ* M 2)) = d' 2 • (rowV ρ' ᵥ* D) := by
    rw [hD, vecMul_add, vecMul_add, vecMul_smul, vecMul_smul, vecMul_smul, smul_add, smul_add, smul_add, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, sub_eq_zero.1 h4, sub_eq_zero.1 h5, mul_comm (d 2) (d' 2)]
  rw [hd', smul_zero] at h7
  have h8 := (smul_eq_zero.1 h7.symm).resolve_left h2'
  have h9 : D = 0 := eq_zero_of_two_rows (by
    rw [dt, rowV, rowV]
    simp only [cons_val_zero, cons_val_one]
    intro h10
    exact hρ (by linear_combination -h10)) h6 h8
  -- compare the determinants
  have key : ∀ {A : Fin 3 → Matrix (Fin 2) (Fin 2) k}, (∀ i, (A i).det = 1) → d 0 • A 0 + d 1 • A 1 + d 2 • A 2 = 0 →
      d 0 ^ 2 + d 1 ^ 2 + d 0 * d 1 * pr (A 0) (A 1) = d 2 ^ 2 := by
    intro A hA h10
    have e : ∀ a b, d 0 * A 0 a b + d 1 * A 1 a b + d 2 * A 2 a b = 0 := fun a b => by simpa using congrFun (congrFun h10 a) b
    have a0 := hA 0
    have a1 := hA 1
    have a2 := hA 2
    rw [det_fin_two] at a0 a1 a2
    rw [pr]
    linear_combination (-(d 0 ^ 2)) * a0 - d 1 ^ 2 * a1 + d 2 ^ 2 * a2 + (d 0 * A 0 1 1 + d 1 * A 1 1 1) * e 0 0 -
      (d 2 * A 2 0 0) * e 1 1 - (d 0 * A 0 1 0 + d 1 * A 1 1 0) * e 0 1 + (d 2 * A 2 0 1) * e 1 0
  have h10 := key hM (hD ▸ h9)
  have h11 := key hN he
  refine hc (mul_left_cancel₀ (mul_ne_zero h0 h1) ?_)
  linear_combination h10 - h11

end Pairing

section Choice

/-- The coefficients of the relation between three rows. -/
def co (r : Fin 3 → Fin 2 → k) : Fin 3 → k := ![dt (r 1) (r 2), dt (r 2) (r 0), dt (r 0) (r 1)]

theorem sum_co (r : Fin 3 → Fin 2 → k) : ∑ i, co r i • r i = 0 := by
  rw [Fin.sum_univ_three]
  exact three_rows (r 0) (r 1) (r 2)

theorem dt_comm (a b : Fin 2 → k) : dt a b = -dt b a := by
  rw [dt, dt]
  ring

theorem const_of_no_single {S : Type*} (s : Fin 3 → S) (h : ∀ i, ∃ i', i' ≠ i ∧ s i' = s i) : ∀ i, s i = s 0 := by
  obtain ⟨a, ha, ha'⟩ := h 0
  obtain ⟨b, hb, hb'⟩ := h 1
  obtain ⟨c, hc, hc'⟩ := h 2
  have a1 : a = 1 ∨ a = 2 := by omega
  have b1 : b = 0 ∨ b = 2 := by omega
  have c1 : c = 0 ∨ c = 1 := by omega
  have h1 : s 1 = s 0 := by
    rcases a1 with rfl | rfl
    · exact ha'
    · rcases b1 with rfl | rfl
      · exact hb'.symm
      · exact hb'.symm.trans ha'
  have h2 : s 2 = s 0 := by
    rcases c1 with rfl | rfl
    · exact hc'.symm
    · exact hc'.symm.trans h1
  intro i
  fin_cases i
  exacts [rfl, h1, h2]

/-- Some partial sum over the indices with one label does not vanish. -/
theorem exists_sum_ne {S : Type*} (c : Fin 3 → k) (N : Fin 3 → Matrix (Fin 2) (Fin 2) k) (s : Fin 3 → S) (hc : ∀ i, c i ≠ 0)
    (hN : ∀ i, (N i).det = 1) (hsum : (∀ i, s i = s 0) → ∑ i, c i • N i ≠ 0) : ∃ s₀, ∑ i with s i = s₀, c i • N i ≠ 0 := by
  by_cases h2 : ∃ i, ∀ i', i' ≠ i → s i' ≠ s i
  · obtain ⟨i, h2⟩ := h2
    refine ⟨s i, ?_⟩
    have h3 : (Finset.univ.filter fun i' => s i' = s i) = {i} := by
      ext i'
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h4 => by_contra fun h5 => h2 i' h5 h4.2, fun h4 => ⟨Finset.mem_univ _, by rw [h4]⟩⟩
    rw [h3, Finset.sum_singleton]
    intro h4
    have h5 : N i = 0 := (smul_eq_zero.1 h4).resolve_left (hc i)
    have h6 := hN i
    rw [h5, det_fin_two] at h6
    simp at h6
  · push Not at h2
    have h3 := const_of_no_single s h2
    refine ⟨s 0, ?_⟩
    rw [Finset.filter_true_of_mem fun i _ => h3 i]
    exact hsum h3

variable {S H : Type*} [Fintype S] [Fintype H] {M M' : H → Matrix (Fin 2) (Fin 2) k}

/-- **The choice of the residues.** -/
theorem exists_parameters (hM : ∀ h, (M h).det = 1) (hM' : ∀ h, (M' h).det = 1) (ha : ∀ h h', h ≠ h' → pr (M h) (M h') ^ 2 ≠ 4)
    (hb : ∀ h h', h ≠ h' → pr (M' h) (M' h') ^ 2 ≠ 4) (hc : ∀ h h', h ≠ h' → pr (M h) (M h') ≠ pr (M' h) (M' h'))
    (hF : Fintype.card (H × H) * 2 + Fintype.card (Fin 3 → H) * 1 + Fintype.card S * (Fintype.card (H × H) * 1) < Fintype.card F)
    (hF' : Fintype.card (((Fin 3 → H) × (Fin 3 → S)) ⊕ S) < Fintype.card F) :
    ∃ (f : S → F) (v : S → Fin 2 → F),
      (∀ h h' s s', (h, s) ≠ (h', s') → dt (rowV (j (f s)) ᵥ* M h) (rowV (j (f s')) ᵥ* M h') ≠ 0) ∧
      (∀ (h : Fin 3 → H) (s : Fin 3 → S), Function.Injective (fun i => (h i, s i)) →
        ∀ Z, ¬∀ i, (rowV (j (f (s i))) ᵥ* M (h i)) ᵥ* Z = (fun a => j (v (s i) a)) ᵥ* M' (h i)) ∧
      ∀ s, (fun a => j (v s a)) ≠ 0 := by
  -- the bad roots
  let U₁ : Finset F := (Finset.univ : Finset (H × H)).biUnion fun p =>
    if p.1 = p.2 then ∅ else Finset.univ.filter fun x : F => dt (rowV (j x) ᵥ* M p.1) (rowV (j x) ᵥ* M p.2) = 0
  let U₂ : Finset F := (Finset.univ : Finset (Fin 3 → H)).biUnion fun t =>
    if Function.Injective t then Finset.univ.filter fun x : F => ∑ i, co (fun i => rowV (j x) ᵥ* M (t i)) i • M' (t i) = 0 ∧
      ∀ i, co (fun i => rowV (j x) ᵥ* M (t i)) i ≠ 0 else ∅
  let r : F → F → Prop := fun x y => ∀ h h', dt (rowV (j x) ᵥ* M h) (rowV (j y) ᵥ* M h') ≠ 0
  have hU₁ : U₁.card ≤ Fintype.card (H × H) * 2 := by
    refine Finset.card_biUnion_le_card_mul _ _ 2 fun p _ => ?_
    split_ifs with h
    · simp
    · simp only [dt_rows]
      exact card_quadratic_le j (coeffs_ne_zero (hM _) (hM _) (ha _ _ h))
  have hU₂ : U₂.card ≤ Fintype.card (Fin 3 → H) * 1 := by
    refine Finset.card_biUnion_le_card_mul _ _ 1 fun t _ => ?_
    split_ifs with h
    · refine Finset.card_le_one.2 fun x hx x' hx' => ?_
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hx'
      by_contra hne
      exact triple_unique (M := fun i => M (t i)) (N := fun i => M' (t i)) (fun i => hM _) (fun i => hM' _)
        (hb _ _ fun h5 => absurd (h h5) (by decide)) (hc _ _ fun h5 => absurd (h h5) (by decide))
        (fun h5 => hne (j.injective h5)) (h2 0) (h2 1) (h4 2) (sum_co _) (sum_co _) h1 h3
    · simp
  have hr : ∀ x y, r x y → r y x := fun x y h h1 h2 h3 => h h2 h1 (by rw [dt_comm, h3, neg_zero])
  have hB : ∀ x, (Finset.univ.filter fun y => ¬r x y).card ≤ Fintype.card (H × H) * 1 := by
    intro x
    have h1 : (Finset.univ.filter fun y => ¬r x y) ⊆ (Finset.univ : Finset (H × H)).biUnion fun p =>
        Finset.univ.filter fun y : F => dt (rowV (j x) ᵥ* M p.1) (rowV (j y) ᵥ* M p.2) = 0 := by
      intro y hy
      have h2 := (Finset.mem_filter.1 hy).2
      simp only [r] at h2
      push Not at h2
      obtain ⟨h, h', h3⟩ := h2
      exact Finset.mem_biUnion.2 ⟨(h, h'), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩⟩
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ 1 fun p _ => ?_)
    simp only [dt_rows']
    exact card_linear_le j (coeffs_ne_zero' (hM p.1) (hM p.2) (j x))
  obtain ⟨f, hf, hf'⟩ := exists_choice (S := S) (U₁ ∪ U₂) r hr ((Finset.card_union_le _ _).trans (Nat.add_le_add hU₁ hU₂))
    (fun x => by convert hB x) hF
  have hrows : ∀ h h' s s', (h, s) ≠ (h', s') → dt (rowV (j (f s)) ᵥ* M h) (rowV (j (f s')) ᵥ* M h') ≠ 0 := by
    intro h h' s s' hne h1
    by_cases hs : s = s'
    · subst hs
      have hh : h ≠ h' := fun h2 => hne (by rw [h2])
      refine hf s (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(h, h'), Finset.mem_univ _, ?_⟩))
      rw [if_neg hh]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    · exact hf' s s' hs h h' h1
  -- the coefficients of the relation between three rows
  let c : (Fin 3 → H) × (Fin 3 → S) → Fin 3 → k := fun t => co fun i => rowV (j (f (t.2 i))) ᵥ* M (t.1 i)
  have hcne : ∀ t : (Fin 3 → H) × (Fin 3 → S), Function.Injective (fun i => (t.1 i, t.2 i)) → ∀ i, c t i ≠ 0 := by
    intro t ht i
    fin_cases i
    · exact hrows _ _ _ _ fun h => absurd (ht h) (by decide)
    · exact hrows _ _ _ _ fun h => absurd (ht h) (by decide)
    · exact hrows _ _ _ _ fun h => absurd (ht h) (by decide)
  let J := {t : (Fin 3 → H) × (Fin 3 → S) // Function.Injective fun i => (t.1 i, t.2 i)} ⊕ S
  let Φ : J → (S → Fin 2 → F) → Fin 2 → k := fun t v => match t with
    | .inl t => ∑ i, c t.1 i • ((fun a => j (v (t.1.2 i) a)) ᵥ* M' (t.1.1 i))
    | .inr s => fun a => j (v s a)
  have hlin : ∀ t v w (x : F), Φ t (v + x • w) = Φ t v + j x • Φ t w := by
    intro t v w x
    have h1 : ∀ s, (fun a => j ((v + x • w) s a)) = (fun a => j (v s a)) + j x • fun a => j (w s a) := fun s => by
      ext a
      simp
    rcases t with t | s
    · change ∑ i, _ = ∑ i, _ + j x • ∑ i, _
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1, add_vecMul, smul_vecMul, smul_add, smul_comm (j x)]
    · exact h1 s
  have hne : ∀ t, ∃ v, Φ t v ≠ 0 := by
    rintro (⟨t, ht⟩ | s)
    · -- the sum over the indices with one label
      have h1 : ∃ s₀, ∑ i with t.2 i = s₀, c t i • M' (t.1 i) ≠ 0 := by
        refine exists_sum_ne (c t) (fun i => M' (t.1 i)) t.2 (hcne t ht) (fun i => hM' _) fun h3 h4 => ?_
        have ht1 : Function.Injective t.1 := fun i i' h5 => ht (Prod.ext h5 ((h3 i).trans (h3 i').symm))
        have h5 : c t = co fun i => rowV (j (f (t.2 0))) ᵥ* M (t.1 i) :=
          congrArg co (funext fun i => by rw [h3 i])
        refine hf (t.2 0) (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t.1, Finset.mem_univ _, ?_⟩))
        rw [if_pos ht1]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h5 ▸ h4, h5 ▸ hcne t ht⟩
      obtain ⟨s₀, h2⟩ := h1
      obtain ⟨b, h3⟩ : ∃ b, (∑ i with t.2 i = s₀, c t i • M' (t.1 i)) b ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h2 (funext hcon)
      refine ⟨Pi.single s₀ (Pi.single b 1), fun h4 => h3 ?_⟩
      rw [← h4]
      change _ = ∑ i, c t i • ((fun a => j ((Pi.single s₀ (Pi.single b 1) : S → Fin 2 → F) (t.2 i) a)) ᵥ* M' (t.1 i))
      have h8 : (∑ i with t.2 i = s₀, c t i • M' (t.1 i)) b = ∑ i with t.2 i = s₀, c t i • M' (t.1 i) b := by
        ext a
        rw [Matrix.sum_apply, Finset.sum_apply]
        rfl
      rw [h8, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h5
      · rw [h5, Pi.single_eq_same]
        have h6 : (fun a => j ((Pi.single b 1 : Fin 2 → F) a)) = Pi.single b 1 := by
          ext a
          by_cases h7 : a = b
          · rw [h7, Pi.single_eq_same, Pi.single_eq_same, _root_.map_one]
          · rw [Pi.single_eq_of_ne h7, Pi.single_eq_of_ne h7, _root_.map_zero]
        rw [h6, single_one_vecMul]
        rfl
      · rw [Pi.single_eq_of_ne h5]
        have h6 : (fun a => j ((0 : Fin 2 → F) a)) = 0 := by
          ext a
          simp
        rw [h6, zero_vecMul, smul_zero]
    · refine ⟨fun _ _ => 1, fun h1 => ?_⟩
      have h2 : j 1 = 0 := congrFun h1 0
      rw [_root_.map_one] at h2
      exact one_ne_zero h2
  have hJ : Fintype.card J < Fintype.card F := by
    refine lt_of_le_of_lt ?_ hF'
    rw [Fintype.card_sum, Fintype.card_sum]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) _
  obtain ⟨v, hv⟩ := exists_nonvanishing j Φ hlin hne hJ
  refine ⟨f, v, hrows, fun h s hinj Z hZ => ?_, fun s => hv (.inr s)⟩
  refine hv (.inl ⟨(h, s), hinj⟩) ?_
  change ∑ i, c (h, s) i • ((fun a => j (v (s i) a)) ᵥ* M' (h i)) = 0
  have h1 : ∑ i, c (h, s) i • (rowV (j (f (s i))) ᵥ* M (h i)) = 0 := sum_co fun i => rowV (j (f (s i))) ᵥ* M (h i)
  rw [← zero_vecMul Z, ← h1, sum_vecMul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_vecMul, hZ i]

end Choice

end Paper4
