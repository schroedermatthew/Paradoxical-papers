import Paper4.EdgeWeights
import Paper4.Blocks
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Paper 4: reducing motions modulo a prime (Section 10)

Real points become imaginary quaternions. A valuation ring `O` of the real numbers that contains `p` in its maximal ideal lets us
reduce all real points, not just rational ones. The motions `x ↦ q (x - c') q⁻¹ + c` and their inverses satisfy an equation
`(s x) q = q x + B` for the edge from `x` to `s x`, where `q` and `B` have the same reduction of rank one. At each point, letters with
positive weight give eigenlines of a single trace-zero matrix after rescaling if necessary. When both endpoints are
integral, the eigenvalues at the two ends add up to −1. The weights then bound the number of edges.
-/

namespace Paper4

open Quaternion
open scoped Classical Matrix

section Maps

/-- The map of quaternions induced by a homomorphism of rings. -/
def mapH {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : ℍ[R] →+* ℍ[S] where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_mul' p q := by ext <;> simp <;> ring

theorem mapH_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (mapH f) := by
  intro p q h
  ext
  · exact hf (congrArg QuaternionAlgebra.re h)
  · exact hf (congrArg QuaternionAlgebra.imI h)
  · exact hf (congrArg QuaternionAlgebra.imJ h)
  · exact hf (congrArg QuaternionAlgebra.imK h)

/-- Quaternions as two by two matrices, with a root of `-1`. -/
def matH {k : Type*} [CommRing k] (i₀ : k) (hi : i₀ * i₀ = -1) : ℍ[k] →+* Matrix (Fin 2) (Fin 2) k where
  toFun q := !![q.re + i₀ * q.imI, q.imJ + i₀ * q.imK; -q.imJ + i₀ * q.imK, q.re - i₀ * q.imI]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-(p.imI * q.imI + p.imK * q.imK)) * hi
    · linear_combination (p.imK * q.imI - p.imI * q.imK) * hi
    · linear_combination (p.imI * q.imK - p.imK * q.imI) * hi
    · linear_combination (-(p.imI * q.imI + p.imK * q.imK)) * hi

/-- The matrix with the image `(1, u)` and the kernel `(1, v)`. -/
def rankOne {k : Type*} [CommRing k] (u v : k) : Matrix (Fin 2) (Fin 2) k := !![v, -1; u * v, -u]

end Maps

section Valuation

variable (O : ValuationSubring ℝ)

/-- The residue of a real number, zero outside of the valuation ring. -/
noncomputable def rd (z : ℝ) : IsLocalRing.ResidueField O := if h : z ∈ O then IsLocalRing.residue O ⟨z, h⟩ else 0

variable {O}

theorem rd_of_mem {z : ℝ} (h : z ∈ O) : rd O z = IsLocalRing.residue O ⟨z, h⟩ := dif_pos h

theorem rd_eq_zero {z : ℝ} (h : O.valuation z < 1) : rd O z = 0 := by
  have h1 : z ∈ O := (O.valuation_le_one_iff z).1 h.le
  rw [rd_of_mem h1, IsLocalRing.residue_eq_zero_iff]
  exact (O.valuation_lt_one_iff ⟨z, h1⟩).2 h

theorem rd_one : rd O 1 = 1 := by
  rw [rd_of_mem O.one_mem]
  exact _root_.map_one (IsLocalRing.residue O)

variable (O)

/-- The largest value of a coordinate. -/
noncomputable def size (x : EuclideanSpace ℝ (Fin 3)) : O.ValueGroup :=
  max (O.valuation (x 0)) (max (O.valuation (x 1)) (O.valuation (x 2)))

variable {O}

theorem val_le_size (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : O.valuation (x i) ≤ size O x := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem exists_val_eq_size (x : EuclideanSpace ℝ (Fin 3)) : ∃ i, O.valuation (x i) = size O x := by
  rcases max_choice (O.valuation (x 0)) (max (O.valuation (x 1)) (O.valuation (x 2))) with h | h
  · exact ⟨0, h.symm⟩
  · rcases max_choice (O.valuation (x 1)) (O.valuation (x 2)) with h' | h'
    · exact ⟨1, (h.trans h').symm⟩
    · exact ⟨2, (h.trans h').symm⟩

theorem div_mem {x : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (h : size O x ≤ O.valuation c) (i : Fin 3) :
    x i / c ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ ((val_le_size x i).trans h) zero_le

end Valuation

section Edge

variable {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O}

/-- The point `x / c`, reduced to a matrix of trace zero. -/
noncomputable def redP (hi : i₀ * i₀ = -1) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) :=
  matH i₀ hi ⟨0, rd O (x 0 / c), rd O (x 1 / c), rd O (x 2 / c)⟩

theorem trace_redP (hi : i₀ * i₀ = -1) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : (redP hi c x).trace = 0 := by
  rw [Matrix.trace_fin_two]
  change (0 + i₀ * rd O (x 0 / c)) + (0 - i₀ * rd O (x 0 / c)) = 0
  ring

/-- The reduction of integral quaternions to matrices. -/
noncomputable def redH (hi : i₀ * i₀ = -1) : ℍ[O] →+* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) :=
  (matH i₀ hi).comp (mapH (IsLocalRing.residue O))

/-- The inclusion of the integral quaternions. -/
noncomputable def incH (O : ValuationSubring ℝ) : ℍ[O] →+* ℍ[ℝ] := mapH O.subtype

theorem incH_injective : Function.Injective (incH O) := mapH_injective Subtype.val_injective

/-- **The reduction of the equation of an edge** from `x` to `y`, after division by a number `c`. The row `λ(v)` is an eigenvector of
the reduction of `x / c`, the row `λ(u)` is one for `y / c`, and the eigenvalues add up to `-1 / c`. -/
theorem edge_relation (hi : i₀ * i₀ = -1) {u v κ : IsLocalRing.ResidueField O} (hκ : κ ≠ 0) {x y : EuclideanSpace ℝ (Fin 3)}
    {Q B : ℍ[O]} (h : emb3 y * incH O Q = incH O Q * emb3 x + incH O B) (hQ : redH hi Q = κ • rankOne u v)
    (hB : redH hi B = redH hi Q) {c : ℝ} (hx : size O x ≤ O.valuation c) (hy : size O y ≤ O.valuation c) (h1 : 1 ≤ O.valuation c) :
    rowV v ᵥ* redP hi c x = eig (redP hi c x) v • rowV v ∧ rowV u ᵥ* redP hi c y = eig (redP hi c y) u • rowV u ∧
      eig (redP hi c x) v + eig (redP hi c y) u = -rd O (1 / c) := by
  have hcm : 1 / c ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, _root_.map_one]
    exact div_le_one_of_le₀ h1 zero_le
  let X : ℍ[O] := ⟨0, ⟨x 0 / c, div_mem hx 0⟩, ⟨x 1 / c, div_mem hx 1⟩, ⟨x 2 / c, div_mem hx 2⟩⟩
  let Y : ℍ[O] := ⟨0, ⟨y 0 / c, div_mem hy 0⟩, ⟨y 1 / c, div_mem hy 1⟩, ⟨y 2 / c, div_mem hy 2⟩⟩
  let e : O := ⟨1 / c, hcm⟩
  have hX : incH O X = c⁻¹ • emb3 x := by ext <;> simp [incH, mapH, X, emb3, div_eq_inv_mul]
  have hY : incH O Y = c⁻¹ • emb3 y := by ext <;> simp [incH, mapH, Y, emb3, div_eq_inv_mul]
  have he : incH O (e : ℍ[O]) = ((1 / c : ℝ) : ℍ[ℝ]) := by
    ext
    · rfl
    · exact _root_.map_zero O.subtype
    · exact _root_.map_zero O.subtype
    · exact _root_.map_zero O.subtype
  have h2 : Y * Q = Q * X + (e : ℍ[O]) * B := by
    apply incH_injective
    rw [_root_.map_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, hX, hY, he, smul_mul_assoc, h, mul_smul_comm, smul_add,
      Quaternion.coe_mul_eq_smul, one_div]
  have hX' : redH hi X = redP hi c x := by
    refine congrArg (matH i₀ hi) ?_
    ext
    · exact _root_.map_zero _
    · exact (rd_of_mem (div_mem hx 0)).symm
    · exact (rd_of_mem (div_mem hx 1)).symm
    · exact (rd_of_mem (div_mem hx 2)).symm
  have hY' : redH hi Y = redP hi c y := by
    refine congrArg (matH i₀ hi) ?_
    ext
    · exact _root_.map_zero _
    · exact (rd_of_mem (div_mem hy 0)).symm
    · exact (rd_of_mem (div_mem hy 1)).symm
    · exact (rd_of_mem (div_mem hy 2)).symm
  have hε : IsLocalRing.residue O e = rd O (1 / c) := (rd_of_mem hcm).symm
  have he' : redH hi (e : ℍ[O]) = rd O (1 / c) • (1 : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)) := by
    rw [← hε]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [redH, matH, mapH]
  -- the equation of the reductions
  have h3 : redP hi c y * rankOne u v = rankOne u v * redP hi c x + rd O (1 / c) • rankOne u v := by
    have h4 := congrArg (redH hi) h2
    rw [_root_.map_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, hX', hY', he', hB, hQ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, one_mul, smul_comm _ κ, ← smul_add] at h4
    exact smul_right_injective _ hκ h4
  have tx := trace_redP hi c x
  have ty := trace_redP hi c y
  rw [Matrix.trace_fin_two] at tx ty
  have e00 := congrFun (congrFun h3 0) 0
  have e01 := congrFun (congrFun h3 0) 1
  have e11 := congrFun (congrFun h3 1) 1
  simp only [rankOne, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00 e01 e11
  refine ⟨rowV_eigen.2 ⟨?_, ?_⟩, rowV_eigen.2 ⟨?_, ?_⟩, ?_⟩
  · rw [eig]
    linear_combination -e00 - v * e01
  · rw [eig]
    ring
  · rw [eig]
    linear_combination e11 - u * e01
  · rw [eig]
    ring
  · rw [eig, eig]
    linear_combination e01 + ty

end Edge

section Weights

variable {A : Type*} (g : A → EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3))

/-- The neighbor of `x` along a letter. -/
def nb (x : EuclideanSpace ℝ (Fin 3)) (s : A × Bool) : EuclideanSpace ℝ (Fin 3) := if s.2 then g s.1 x else (g s.1).symm x

variable {g} {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O}

/-- The root that belongs to a letter. -/
def rt {k : Type*} (u v : A → k) (s : A × Bool) : k := if s.2 then v s.1 else u s.1

/-- **Statement (69).** Every letter `s` has integral quaternions `Q` and `B` with `(s x) Q = Q x + B` for all points `x`. Both have the
same reduction, which is up to the sign the matrix `l(ρ') λ(ρ)` for the numbers `ρ'` and `ρ` of the inverse letter and of the letter. -/
def Reduces (g : A → EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3)) (hi : i₀ * i₀ = -1)
    (ρ : A × Bool → IsLocalRing.ResidueField O) : Prop :=
  ∀ s : A × Bool, ∃ Q B : ℍ[O], (∀ x, emb3 (nb g x s) * incH O Q = incH O Q * emb3 x + incH O B) ∧
    (∃ κ : IsLocalRing.ResidueField O, (κ = 1 ∨ κ = -1) ∧ redH hi Q = κ • rankOne (ρ (s.1, !s.2)) (ρ s)) ∧ redH hi B = redH hi Q

theorem nb_nb (x : EuclideanSpace ℝ (Fin 3)) (s : A × Bool) : nb g (nb g x s) (s.1, !s.2) = x := by
  obtain ⟨a, b⟩ := s
  cases b
  · exact (g a).apply_symm_apply x
  · exact (g a).symm_apply_apply x

theorem letter_relation {hi : i₀ * i₀ = -1} {ρ : A × Bool → IsLocalRing.ResidueField O} (h : Reduces g hi ρ)
    (x : EuclideanSpace ℝ (Fin 3)) (s : A × Bool) {c : ℝ} (hx : size O x ≤ O.valuation c)
    (hn : size O (nb g x s) ≤ O.valuation c) (h1 : 1 ≤ O.valuation c) :
    rowV (ρ s) ᵥ* redP hi c x = eig (redP hi c x) (ρ s) • rowV (ρ s) ∧
      eig (redP hi c x) (ρ s) + eig (redP hi c (nb g x s)) (ρ (s.1, !s.2)) = -rd O (1 / c) := by
  obtain ⟨Q, B, h2, ⟨κ, hκ, hQ⟩, hB⟩ := h s
  have hκ' : κ ≠ 0 := by
    rcases hκ with rfl | rfl
    exacts [one_ne_zero, neg_ne_zero.2 one_ne_zero]
  obtain ⟨h3, -, h4⟩ := edge_relation hi hκ' (h2 x) hQ hB hx hn h1
  exact ⟨h3, h4⟩

variable (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]

/-- **The weight of an edge end.** If both ends of the edge are integral, the eigenvalue decides. Otherwise the end with the larger
value gets all the weight, and equal ends share it. -/
noncomputable def endWeight (hi : i₀ * i₀ = -1) (g : A → EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3))
    (ρ : A × Bool → IsLocalRing.ResidueField O) (x : EuclideanSpace ℝ (Fin 3)) (s : A × Bool) : ℕ :=
  if size O x ≤ 1 ∧ size O (nb g x s) ≤ 1 then residueWeight p (eig (redP hi 1 x) (ρ s))
  else if size O (nb g x s) < size O x then 2 * p else if size O (nb g x s) = size O x then p else 0

/-- Section 10.2. If either endpoint is outside the integral region, the two weights sum to 2p. -/
theorem endWeight_edge_of_not_integral {hi : i₀ * i₀ = -1} {ρ : A × Bool → IsLocalRing.ResidueField O}
    {x : EuclideanSpace ℝ (Fin 3)} {s : A × Bool} (h : 1 < size O x ∨ 1 < size O (nb g x s)) :
    endWeight p hi g ρ x s + endWeight p hi g ρ (nb g x s) (s.1, !s.2) = 2 * p := by
  have h1 : ¬(size O x ≤ 1 ∧ size O (nb g x s) ≤ 1) := fun h2 => h.elim h2.1.not_gt h2.2.not_gt
  have h1' : ¬(size O (nb g x s) ≤ 1 ∧ size O x ≤ 1) := fun h2 => h1 h2.symm
  rw [endWeight, endWeight, nb_nb, ite_eq_right h1, ite_eq_right h1']
  rcases lt_trichotomy (size O (nb g x s)) (size O x) with h2 | h2 | h2
  · rw [ite_eq_left h2, ite_eq_right h2.not_gt, ite_eq_right h2.ne', add_zero]
  · rw [ite_eq_right h2.not_lt, ite_eq_left h2, ite_eq_right h2.symm.not_lt, ite_eq_left h2.symm, two_mul]
  · rw [ite_eq_right h2.not_gt, ite_eq_right h2.ne', ite_eq_left h2, zero_add]

/-- **Statement (71).** -/
theorem endWeight_edge {hi : i₀ * i₀ = -1} {ρ : A × Bool → IsLocalRing.ResidueField O} (h : Reduces g hi ρ)
    (x : EuclideanSpace ℝ (Fin 3)) (s : A × Bool) :
    2 * (p - 1) ≤ endWeight p hi g ρ x s + endWeight p hi g ρ (nb g x s) (s.1, !s.2) := by
  by_cases h1 : size O x ≤ 1 ∧ size O (nb g x s) ≤ 1
  · rw [endWeight, endWeight, nb_nb, ite_eq_left h1, ite_eq_left h1.symm]
    have hv : O.valuation (1 : ℝ) = 1 := _root_.map_one _
    obtain ⟨-, h2⟩ := letter_relation h x s (h1.1.trans_eq hv.symm) (h1.2.trans_eq hv.symm) hv.ge
    rw [div_one, rd_one] at h2
    have h3 : eig (redP hi 1 (nb g x s)) (ρ (s.1, !s.2)) = -eig (redP hi 1 x) (ρ s) - 1 := by linear_combination h2
    rw [h3]
    exact residueWeight_edge p _
  · have hout : 1 < size O x ∨ 1 < size O (nb g x s) := by
      rw [← not_le, ← not_le]
      exact not_and_or.mp h1
    rw [endWeight_edge_of_not_integral p hout]
    omega

theorem endWeight_le (hi : i₀ * i₀ = -1) (ρ : A × Bool → IsLocalRing.ResidueField O) (x : EuclideanSpace ℝ (Fin 3)) (s : A × Bool) :
    endWeight p hi g ρ x s ≤ 2 * p := by
  rw [endWeight]
  split_ifs
  · exact residueWeight_le p _
  · exact le_rfl
  · omega
  · omega

omit [Fact p.Prime] in
/-- After division by the largest coordinate the reduction does not vanish. -/
theorem redP_ne_zero (h2 : (2 : IsLocalRing.ResidueField O) ≠ 0) (hi : i₀ * i₀ = -1) {x : EuclideanSpace ℝ (Fin 3)} {j : Fin 3}
    (hc : x j ≠ 0) : redP hi (x j) x ≠ 0 := by
  set c := x j with hcdef
  intro h
  have hi0 : i₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hi
    exact one_ne_zero (neg_eq_zero.1 hi.symm)
  have h3 : 0 + i₀ * rd O (x 0 / c) = 0 := congrFun (congrFun h 0) 0
  have h4 : rd O (x 1 / c) + i₀ * rd O (x 2 / c) = 0 := congrFun (congrFun h 0) 1
  have h5 : -rd O (x 1 / c) + i₀ * rd O (x 2 / c) = 0 := congrFun (congrFun h 1) 0
  have h6 : rd O (x 0 / c) = 0 := (mul_eq_zero.1 ((zero_add _).symm.trans h3)).resolve_left hi0
  have h7 : 2 * rd O (x 1 / c) = 0 := by linear_combination h4 - h5
  have h8 : 2 * (i₀ * rd O (x 2 / c)) = 0 := by linear_combination h4 + h5
  have h9 : ∀ i, rd O (x i / c) = 0 := by
    intro i
    fin_cases i
    · exact h6
    · exact (mul_eq_zero.1 h7).resolve_left h2
    · exact (mul_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left h2)).resolve_left hi0
  have h10 := h9 j
  rw [← hcdef, div_self hc, rd_one] at h10
  exact one_ne_zero h10

/-- **Statement (72).** -/
theorem endWeight_vertex [Fintype A] (h2 : (2 : IsLocalRing.ResidueField O) ≠ 0) {hi : i₀ * i₀ = -1}
    {ρ : A × Bool → IsLocalRing.ResidueField O} (h : Reduces g hi ρ) (hρ : Function.Injective ρ)
    (x : EuclideanSpace ℝ (Fin 3)) : ∑ s, endWeight p hi g ρ x s ≤ 2 * p := by
  have hv : O.valuation (1 : ℝ) = 1 := _root_.map_one _
  rcases le_or_gt (size O x) 1 with hx | hx
  · -- an integral point
    have hrel : ∀ s, endWeight p hi g ρ x s ≠ 0 → size O (nb g x s) ≤ 1 := by
      intro s hs
      by_contra hcon
      rw [not_le] at hcon
      refine hs ?_
      rw [endWeight, ite_eq_right fun h3 => absurd h3.2 (not_le.2 hcon), ite_eq_right (hx.trans hcon.le).not_gt,
        ite_eq_right (hx.trans_lt hcon).ne']
    refine sum_weights_le h2 (trace_redP hi 1 x) hρ _ (fun s hs => (letter_relation h x s (hx.trans_eq hv.symm)
      ((hrel s hs).trans_eq hv.symm) hv.ge).1) (endWeight_le p hi ρ x) (fun s s' _ hs hs' h3 => ?_) fun h3 s => ?_
    · have hne : eig (redP hi 1 x) (ρ s) ≠ 0 := by
        intro hz
        apply hs
        rw [endWeight, ite_eq_left ⟨hx, hrel s hs⟩, hz, residueWeight_zero]
      rw [endWeight, ite_eq_left ⟨hx, hrel s hs⟩, endWeight, ite_eq_left ⟨hx, hrel s' hs'⟩, eq_neg_of_add_eq_zero_right h3]
      exact (residueWeight_neg_of_ne_zero p hne).le
    · by_contra hs
      refine hs ?_
      rw [endWeight, ite_eq_left ⟨hx, hrel s hs⟩, h3, eig, Matrix.zero_apply, Matrix.zero_apply, mul_zero, sub_zero]
      exact residueWeight_zero p
  · -- a point outside of the valuation ring
    obtain ⟨j, hj⟩ := exists_val_eq_size (O := O) x
    set c := x j with hcdef
    have hc : c ≠ 0 := by
      intro h3
      rw [h3, _root_.map_zero] at hj
      rw [← hj] at hx
      exact absurd hx (not_lt.2 zero_le)
    have hc1 : 1 ≤ O.valuation c := hj ▸ hx.le
    have hcr : rd O (1 / c) = 0 := by
      refine rd_eq_zero ?_
      rw [map_div₀, _root_.map_one, hj]
      exact (div_lt_one₀ (zero_lt_one.trans hx)).2 hx
    have hne : redP hi c x ≠ 0 := redP_ne_zero h2 hi hc
    have hrel : ∀ s, endWeight p hi g ρ x s ≠ 0 → size O (nb g x s) ≤ size O x := by
      intro s hs
      by_contra hcon
      rw [not_le] at hcon
      refine hs ?_
      rw [endWeight, ite_eq_right fun h3 => absurd h3.1 (not_le.2 hx), ite_eq_right hcon.not_gt, ite_eq_right hcon.ne']
    have hlet : ∀ s, endWeight p hi g ρ x s ≠ 0 → _ := fun s hs =>
      letter_relation h x s hj.ge ((hrel s hs).trans_eq hj.symm) hc1
    -- a neighbor with a smaller value belongs to the eigenvalue zero
    have hsmall : ∀ s, endWeight p hi g ρ x s ≠ 0 → size O (nb g x s) < size O x → eig (redP hi c x) (ρ s) = 0 := by
      intro s hs hlt
      have h3 : ∀ i, rd O (nb g x s i / c) = 0 := fun i => by
        refine rd_eq_zero ?_
        rw [map_div₀, hj]
        exact (div_lt_one₀ (zero_lt_one.trans hx)).2 ((val_le_size _ i).trans_lt hlt)
      have h4 : redP hi c (nb g x s) = 0 := by
        rw [redP, h3, h3, h3]
        exact _root_.map_zero (matH i₀ hi)
      have h5 := (hlet s hs).2
      rwa [h4, hcr, neg_zero, eig, eig, Matrix.zero_apply, Matrix.zero_apply, mul_zero, sub_zero, add_zero] at h5
    have heq : ∀ s s', s ≠ s' → endWeight p hi g ρ x s ≠ 0 → endWeight p hi g ρ x s' ≠ 0 → endWeight p hi g ρ x s = p := by
      intro s s' hss hs hs'
      have h3 : ¬size O (nb g x s) < size O x := fun hlt =>
        hne (eq_zero_of_eigen (trace_redP hi c x) (hlet s hs).1 (hlet s' hs').1 (hρ.ne hss) (hsmall s hs hlt))
      rw [endWeight, ite_eq_right fun h4 => absurd h4.1 (not_le.2 hx), ite_eq_right h3, ite_eq_left ((hrel s hs).antisymm (not_lt.1 h3))]
    refine sum_weights_le h2 (trace_redP hi c x) hρ _ (fun s hs => (hlet s hs).1) (endWeight_le p hi ρ x) (fun s s' hss hs hs' _ => ?_)
      fun h3 => absurd h3 hne
    rw [heq s s' hss hs hs', heq s' s hss.symm hs' hs]
    omega

/-- **The edge count in dimension three.** -/
theorem card_edges_le_of_reduces [Fintype A] (h2 : (2 : IsLocalRing.ResidueField O) ≠ 0) {hi : i₀ * i₀ = -1}
    {ρ : A × Bool → IsLocalRing.ResidueField O} (h : Reduces g hi ρ) (hρ : Function.Injective ρ)
    (Y : Finset (EuclideanSpace ℝ (Fin 3))) (K : Finset (EuclideanSpace ℝ (Fin 3) × A))
    (hK : ∀ e ∈ K, e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) : (p - 1) * K.card ≤ p * Y.card := by
  have h1 := card_edges_le_of_weights (fun a => g a) (fun a => (g a).injective) (endWeight p hi g ρ)
    (fun x a => endWeight_edge p h x (a, true)) (endWeight_vertex p h2 h hρ) Y K hK
  rw [mul_assoc, mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

end Weights

end Paper4
