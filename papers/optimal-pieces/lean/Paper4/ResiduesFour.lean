import Paper4.TreeCount
import Paper4.FourSpace

/-!
# Paper 4: residues of motions in dimension four

Points of four-dimensional space are quaternions. Let `O` be a valuation ring of the real numbers whose residue field has a root of
`-1`. An integral quaternion reduces to a two by two matrix. A motion is *hyperbolic* if its left quaternion has rank one after
reduction and its right quaternion reduces to one. At an edge of such a motion one end satisfies an equation with a kernel line,
or both ends are integral and satisfy an inhomogeneous equation (`ExitLetter.exits`).
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Rows

/-- The determinant of two rows. -/
def dt {k : Type*} [CommRing k] (a b : Fin 2 → k) : k := a 0 * b 1 - a 1 * b 0

variable {k : Type*} [Field k]

theorem vecMul_two (a : Fin 2 → k) (M : Matrix (Fin 2) (Fin 2) k) : a ᵥ* M = ![a 0 * M 0 0 + a 1 * M 1 0, a 0 * M 0 1 + a 1 * M 1 1] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem eq_zero_of_two_rows {a b : Fin 2 → k} {Z : Matrix (Fin 2) (Fin 2) k} (h : dt a b ≠ 0) (ha : a ᵥ* Z = 0) (hb : b ᵥ* Z = 0) :
    Z = 0 := by
  rw [vecMul_two] at ha hb
  have a0 := congrFun ha 0
  have a1 := congrFun ha 1
  have b0 := congrFun hb 0
  have b1 := congrFun hb 1
  simp only [cons_val_zero, cons_val_one, Pi.zero_apply] at a0 a1 b0 b1
  rw [dt] at h
  ext i j
  fin_cases i <;> fin_cases j <;> refine (mul_eq_zero.1 (?_ : (a 0 * b 1 - a 1 * b 0) * _ = 0)).resolve_left h
  · change _ * Z 0 0 = 0
    linear_combination b 1 * a0 - a 1 * b0
  · change _ * Z 0 1 = 0
    linear_combination b 1 * a1 - a 1 * b1
  · change _ * Z 1 0 = 0
    linear_combination a 0 * b0 - b 0 * a0
  · change _ * Z 1 1 = 0
    linear_combination a 0 * b1 - b 0 * a1

/-- The linear relation between three rows. -/
theorem three_rows (a b c : Fin 2 → k) : dt b c • a + dt c a • b + dt a b • c = 0 := by
  ext i
  fin_cases i <;> simp [dt] <;> ring

theorem rankOne_mul_eq_zero {u v : k} {M : Matrix (Fin 2) (Fin 2) k} (h : rankOne u v * M = 0) : rowV v ᵥ* M = 0 := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [rankOne, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    Matrix.zero_apply] at h0 h1
  rw [vecMul_two, rowV]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

end Rows

variable {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O} (hi : i₀ * i₀ = -1)

section Red

/-- The real quaternion `X` is integral and reduces to the matrix `M`. -/
def Red (X : ℍ[ℝ]) (M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)) : Prop := ∃ Y : ℍ[O], incH O Y = X ∧ redH hi Y = M

variable {hi} {X X' : ℍ[ℝ]} {M M' : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)}

theorem Red.unique (h : Red hi X M) (h' : Red hi X M') : M = M' := by
  obtain ⟨Y, h1, h2⟩ := h
  obtain ⟨Y', h3, h4⟩ := h'
  rw [← h2, ← h4, incH_injective (h1.trans h3.symm)]

theorem Red.zero : Red hi (0 : ℍ[ℝ]) 0 := ⟨0, _root_.map_zero _, _root_.map_zero _⟩

theorem Red.one : Red hi (1 : ℍ[ℝ]) 1 := ⟨1, _root_.map_one _, _root_.map_one _⟩

theorem Red.mul (h : Red hi X M) (h' : Red hi X' M') : Red hi (X * X') (M * M') := by
  obtain ⟨Y, rfl, rfl⟩ := h
  obtain ⟨Y', rfl, rfl⟩ := h'
  exact ⟨Y * Y', _root_.map_mul _ _ _, _root_.map_mul _ _ _⟩

theorem Red.add (h : Red hi X M) (h' : Red hi X' M') : Red hi (X + X') (M + M') := by
  obtain ⟨Y, rfl, rfl⟩ := h
  obtain ⟨Y', rfl, rfl⟩ := h'
  exact ⟨Y + Y', _root_.map_add _ _ _, _root_.map_add _ _ _⟩

theorem Red.sub (h : Red hi X M) (h' : Red hi X' M') : Red hi (X - X') (M - M') := by
  obtain ⟨Y, rfl, rfl⟩ := h
  obtain ⟨Y', rfl, rfl⟩ := h'
  exact ⟨Y - Y', _root_.map_sub _ _ _, _root_.map_sub _ _ _⟩

theorem redH_star_eq (Y : ℍ[O]) : redH hi (star Y) = (redH hi Y).adjugate := by
  rw [redH_apply, redH_apply, adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem Red.star (h : Red hi X M) : Red hi (star X) M.adjugate := by
  obtain ⟨Y, rfl, rfl⟩ := h
  exact ⟨Star.star Y, incH_star _, redH_star_eq _⟩

theorem Red.smul (c : O) (h : Red hi X M) : Red hi ((c : ℝ) • X) (IsLocalRing.residue O c • M) := by
  obtain ⟨Y, rfl, rfl⟩ := h
  refine ⟨c • Y, ?_, ?_⟩
  · ext <;> simp [incH, mapH]
  · rw [redH_apply, redH_apply]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring

theorem Red.smul_small {c : ℝ} (hc : O.valuation c < 1) (h : Red hi X M) : Red hi (c • X) 0 := by
  have hcO : c ∈ O := (O.valuation_le_one_iff c).1 hc.le
  have h1 := h.smul ⟨c, hcO⟩
  rwa [(IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 hc), zero_smul] at h1

/-- The determinant is the reduction of the norm. -/
theorem det_redH (Y : ℍ[O]) : (redH hi Y).det = IsLocalRing.residue O (normSq Y) := by
  rw [redH_apply, det_fin_two_of, normSq_def']
  simp only [_root_.map_add, _root_.map_pow]
  linear_combination (-(IsLocalRing.residue O Y.imI) ^ 2 - (IsLocalRing.residue O Y.imK) ^ 2) * hi

theorem Red.det_one (h : Red hi X M) (hX : normSq X = 1) : M.det = 1 := by
  obtain ⟨Y, rfl, rfl⟩ := h
  rw [det_redH, show normSq Y = 1 from Subtype.ext ?_, _root_.map_one]
  rw [normSq_def'] at hX ⊢
  simpa [incH, mapH] using hX

/-- A quaternion that reduces to zero has coordinates that reduce to zero. -/
theorem redH_eq_zero (h2 : (2 : IsLocalRing.ResidueField O) ≠ 0) {Y : ℍ[O]} (h : redH hi Y = 0) : IsLocalRing.residue O Y.re = 0 ∧
    IsLocalRing.residue O Y.imI = 0 ∧ IsLocalRing.residue O Y.imJ = 0 ∧ IsLocalRing.residue O Y.imK = 0 := by
  have hi0 : i₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hi
    exact neg_ne_zero.2 one_ne_zero hi.symm
  rw [redH_apply] at h
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.zero_apply] at e00 e01 e10 e11
  have key : ∀ {c z : IsLocalRing.ResidueField O}, c ≠ 0 → c * z = 0 → z = 0 := fun hc h => (mul_eq_zero.1 h).resolve_left hc
  refine ⟨key h2 ?_, key (mul_ne_zero h2 hi0) ?_, key h2 ?_, key (mul_ne_zero h2 hi0) ?_⟩
  · linear_combination e00 + e11
  · linear_combination e00 - e11
  · linear_combination e01 - e10
  · linear_combination e01 + e10

end Red

section Points

variable {hi} {x y : 𝔽} {Z Z' : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)}

theorem exists_red (h : ∀ i, x i ∈ O) : ∃ Z, Red hi (emb4 x) Z :=
  ⟨_, ⟨⟨x 0, h 0⟩, ⟨x 1, h 1⟩, ⟨x 2, h 2⟩, ⟨x 3, h 3⟩⟩, by ext <;> rfl, rfl⟩

theorem Red.mem (h : Red hi (emb4 x) Z) (i : Fin 4) : x i ∈ O := by
  obtain ⟨Y, h1, -⟩ := h
  have h0 : ((Y.re : O) : ℝ) = x 0 := congrArg QuaternionAlgebra.re h1
  have h2 : ((Y.imI : O) : ℝ) = x 1 := congrArg QuaternionAlgebra.imI h1
  have h3 : ((Y.imJ : O) : ℝ) = x 2 := congrArg QuaternionAlgebra.imJ h1
  have h4 : ((Y.imK : O) : ℝ) = x 3 := congrArg QuaternionAlgebra.imK h1
  fin_cases i
  · exact h0 ▸ Y.re.2
  · exact h2 ▸ Y.imI.2
  · exact h3 ▸ Y.imJ.2
  · exact h4 ▸ Y.imK.2

/-- Two points are both integral, or a common factor makes them integral and not both small. -/
theorem exists_normal (hi : i₀ * i₀ = -1) (h2 : (2 : IsLocalRing.ResidueField O) ≠ 0) (x y : 𝔽) : (∀ i, x i ∈ O ∧ y i ∈ O) ∨
    ∃ m : ℝ, O.valuation m < 1 ∧ ∃ Z Z', Red hi (m • emb4 x) Z ∧ Red hi (m • emb4 y) Z' ∧ (Z ≠ 0 ∨ Z' ≠ 0) := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun s : Fin 4 ⊕ Fin 4 => O.valuation (Sum.elim x y s)
  by_cases h1 : O.valuation (Sum.elim x y j) ≤ 1
  · left
    exact fun i => ⟨(O.valuation_le_one_iff _).1 ((hj (.inl i)).trans h1), (O.valuation_le_one_iff _).1 ((hj (.inr i)).trans h1)⟩
  · right
    rw [not_le] at h1
    set f := Sum.elim x y j with hf
    have hf0 : f ≠ 0 := by
      intro h
      rw [h, _root_.map_zero] at h1
      exact absurd h1 (not_lt.2 zero_le_one)
    have hv0 : O.valuation f ≠ 0 := (_root_.map_ne_zero _).2 hf0
    have hmem : ∀ s, f⁻¹ * Sum.elim x y s ∈ O := by
      intro s
      rw [← O.valuation_le_one_iff, _root_.map_mul, _root_.map_inv₀]
      calc (O.valuation f)⁻¹ * O.valuation (Sum.elim x y s) ≤ (O.valuation f)⁻¹ * O.valuation f := mul_le_mul_right (hj s) _
        _ = 1 := inv_mul_cancel₀ hv0
    have key : ∀ z : 𝔽, (∀ i, f⁻¹ * z i ∈ O) → ∃ Z, Red hi (f⁻¹ • emb4 z) Z ∧ ((∃ i, f⁻¹ * z i = 1) → Z ≠ 0) := by
      intro z hz
      refine ⟨_, ⟨⟨⟨_, hz 0⟩, ⟨_, hz 1⟩, ⟨_, hz 2⟩, ⟨_, hz 3⟩⟩, by ext <;> rfl, rfl⟩, ?_⟩
      rintro ⟨i, h3⟩ h4
      obtain ⟨a0, a1, a2, a3⟩ := redH_eq_zero h2 h4
      have hone : IsLocalRing.residue O ⟨f⁻¹ * z i, hz i⟩ = 1 := by
        rw [show (⟨f⁻¹ * z i, hz i⟩ : O) = 1 from Subtype.ext h3, _root_.map_one]
      fin_cases i
      · exact one_ne_zero (hone.symm.trans a0)
      · exact one_ne_zero (hone.symm.trans a1)
      · exact one_ne_zero (hone.symm.trans a2)
      · exact one_ne_zero (hone.symm.trans a3)
    obtain ⟨Z, h3, h4⟩ := key x fun i => hmem (.inl i)
    obtain ⟨Z', h5, h6⟩ := key y fun i => hmem (.inr i)
    refine ⟨f⁻¹, ?_, Z, Z', h3, h5, ?_⟩
    · rw [_root_.map_inv₀]
      exact inv_lt_one_of_one_lt₀ h1
    · rcases j with i | i
      · exact Or.inl (h4 ⟨i, inv_mul_cancel₀ hf0⟩)
      · exact Or.inr (h6 ⟨i, inv_mul_cancel₀ hf0⟩)

/-- Two normalizations of one quaternion have proportional reductions. -/
theorem red_parallel {X : ℍ[ℝ]} {m m' : ℝ} (h : Red hi (m • X) Z) (h' : Red hi (m' • X) Z') (hZ : Z ≠ 0) (hZ' : Z' ≠ 0) :
    ∃ t : IsLocalRing.ResidueField O, t ≠ 0 ∧ Z' = t • Z := by
  have hm : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact hZ (h.unique Red.zero)
  have hm' : m' ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h'
    exact hZ' (h'.unique Red.zero)
  rcases O.mem_or_inv_mem (m' / m) with h1 | h1
  · have h2 := h.smul ⟨m' / m, h1⟩
    rw [smul_smul, show ((⟨m' / m, h1⟩ : O) : ℝ) * m = m' from div_mul_cancel₀ _ hm] at h2
    have h3 := h'.unique h2
    refine ⟨_, fun h4 => hZ' ?_, h3⟩
    rw [h3, h4, zero_smul]
  · rw [inv_div] at h1
    have h2 := h'.smul ⟨m / m', h1⟩
    rw [smul_smul, show ((⟨m / m', h1⟩ : O) : ℝ) * m' = m from div_mul_cancel₀ _ hm'] at h2
    have h3 := h.unique h2
    have h4 : IsLocalRing.residue O ⟨m / m', h1⟩ ≠ 0 := by
      intro h4
      rw [h4, zero_smul] at h3
      exact hZ h3
    exact ⟨_, inv_ne_zero h4, by rw [h3, inv_smul_smul₀ h4]⟩

end Points

section Exits

/-- An exit of the first kind: the normalized reduction of `x` is not zero, and the row of `ρ` kills it. -/
def ExitOne (ρ : IsLocalRing.ResidueField O) (x : 𝔽) : Prop :=
  ∃ m Z, O.valuation m < 1 ∧ Red hi (m • emb4 x) Z ∧ Z ≠ 0 ∧ rowV ρ ᵥ* Z = 0

/-- An exit of the second kind: `x` is integral, and the row of `ρ` maps its reduction to `w`. -/
def ExitTwo (ρ : IsLocalRing.ResidueField O) (w : Fin 2 → IsLocalRing.ResidueField O) (x : 𝔽) : Prop :=
  ∃ Z, Red hi (emb4 x) Z ∧ rowV ρ ᵥ* Z = w

/-- A motion that is hyperbolic on the left and trivial on the right after reduction. -/
def ExitLetter (γ : 𝔽 → 𝔽) (ρ' ρ : IsLocalRing.ResidueField O) (w : Fin 2 → IsLocalRing.ResidueField O) : Prop :=
  ∃ (ν : ℝ) (A B c c' : ℍ[ℝ]) (t : IsLocalRing.ResidueField O) (Γ Γ' : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)),
    O.valuation ν < 1 ∧ (∀ x, ν • (emb4 (γ x) - c) = A * (emb4 x - c') * B) ∧ t ≠ 0 ∧ Red hi A (t • rankOne ρ' ρ) ∧ Red hi B 1 ∧
      Red hi c Γ ∧ Red hi c' Γ' ∧ rowV ρ ᵥ* Γ' = w

variable {hi} {γ γ' : 𝔽 → 𝔽} {ρ ρ' : IsLocalRing.ResidueField O} {w w' : Fin 2 → IsLocalRing.ResidueField O}

theorem ExitLetter.two (h : ExitLetter hi γ ρ' ρ w) {x : 𝔽} {Z Z' : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)}
    (hx : Red hi (emb4 x) Z) (hy : Red hi (emb4 (γ x)) Z') : rowV ρ ᵥ* Z = w := by
  obtain ⟨ν, A, B, c, c', t, Γ, Γ', hν, h1, ht, hA, hB, hc, hc', hw⟩ := h
  have h2 := (hy.sub hc).smul_small hν
  rw [h1] at h2
  have h3 := h2.unique ((hA.mul (hx.sub hc')).mul hB)
  rw [mul_one, smul_mul_assoc] at h3
  have h4 := rankOne_mul_eq_zero ((smul_eq_zero.1 h3.symm).resolve_left ht)
  rw [vecMul_sub, hw, sub_eq_zero] at h4
  exact h4

theorem ExitLetter.one (h : ExitLetter hi γ ρ' ρ w) {x : 𝔽} {Z Z' : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)} {m : ℝ}
    (hm : O.valuation m < 1) (hx : Red hi (m • emb4 x) Z) (hy : Red hi (m • emb4 (γ x)) Z') : rowV ρ ᵥ* Z = 0 := by
  obtain ⟨ν, A, B, c, c', t, Γ, Γ', hν, h1, ht, hA, hB, hc, hc', hw⟩ := h
  have h2 := (hy.sub (hc.smul_small hm)).smul_small hν
  have h5 : ν • (m • emb4 (γ x) - m • c) = A * (m • emb4 x - m • c') * B := by
    rw [← smul_sub, ← smul_sub, smul_comm, h1, mul_smul_comm, smul_mul_assoc]
  rw [h5] at h2
  have h3 := h2.unique ((hA.mul (hx.sub (hc'.smul_small hm))).mul hB)
  rw [mul_one, sub_zero, smul_mul_assoc] at h3
  exact rankOne_mul_eq_zero ((smul_eq_zero.1 h3.symm).resolve_left ht)

/-- **The ends of an edge.** -/
theorem ExitLetter.exits (h2 : (2 : IsLocalRing.ResidueField O) ≠ 0) (h : ExitLetter hi γ ρ' ρ w) (h' : ExitLetter hi γ' ρ ρ' w')
    (hγ : ∀ x, γ' (γ x) = x) (x : 𝔽) :
    (ExitTwo hi ρ w x ∧ ExitTwo hi ρ' w' (γ x)) ∨ ExitOne hi ρ x ∨ ExitOne hi ρ' (γ x) := by
  rcases exists_normal hi h2 x (γ x) with h1 | ⟨m, hm, Z, Z', hZ, hZ', h1⟩
  · left
    obtain ⟨Z, hZ⟩ := exists_red (hi := hi) fun i => (h1 i).1
    obtain ⟨Z', hZ'⟩ := exists_red (hi := hi) fun i => (h1 i).2
    exact ⟨⟨Z, hZ, h.two hZ hZ'⟩, Z', hZ', h'.two hZ' (by rw [hγ]; exact hZ)⟩
  · right
    rcases h1 with h1 | h1
    · exact Or.inl ⟨m, Z, hm, hZ, h1, h.one hm hZ hZ'⟩
    · exact Or.inr ⟨m, Z', hm, hZ', h1, h'.one hm hZ' (by rw [hγ]; exact hZ)⟩

theorem not_exitOne_zero : ¬ExitOne hi ρ (0 : 𝔽) := by
  rintro ⟨m, Z, -, h1, h3, -⟩
  rw [emb4_zero, smul_zero] at h1
  exact h3 (h1.unique Red.zero)

theorem not_exitTwo_zero (hw : w ≠ 0) : ¬ExitTwo hi ρ w (0 : 𝔽) := by
  rintro ⟨Z, h1, h3⟩
  rw [emb4_zero] at h1
  rw [h1.unique Red.zero, vecMul_zero] at h3
  exact hw h3.symm

/-- An exit of the first kind is not integral. -/
theorem ExitOne.not_red {x : 𝔽} (h : ExitOne hi ρ x) {Z : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)}
    (hZ : Red hi (emb4 x) Z) : False := by
  obtain ⟨m, Z', hm, h1, h2, -⟩ := h
  exact h2 (h1.unique (hZ.smul_small hm))

end Exits

end Paper4
