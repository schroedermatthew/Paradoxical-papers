import LampSpeed.StripArrays
import Mathlib.Data.Int.Interval

/-! §2, Lemma 1. The relation given by a polynomial compresses the
last coefficient to a small residue. The remaining coefficients may
grow exponentially, but only a fixed number of them survive unreduced. -/

open Finset LaurentPolynomial
namespace LampSpeed.Strip

variable {N : Type} [AddCommGroup N] [Module R N]

/-- The coefficients of a shifted relation at its lower sites. -/
private def tailCoeff (f : ℕ → ℤ) (d i : ℕ) : ℤ :=
  if d ≤ i then f (i-d) else 0

private theorem tail_sum {A : Type} [AddCommMonoid A] (f : ℕ → ℤ)
    (d q : ℕ) (g : ℕ → ℤ → A) (h : ∀ i, g i 0 = 0) :
    (∑ i ∈ range (d+q), g i (tailCoeff f d i)) =
      ∑ j ∈ range q, g (d+j) (f j) := by
  rw [sum_range_add]
  have e : (∑ i ∈ range d, g i (tailCoeff f d i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [tailCoeff, not_le.mpr (mem_range.mp hi), h]
  rw [e, zero_add]
  simp [tailCoeff]

/-- A generator killed by the relation satisfies its translate at every site. -/
private theorem shifted_relation {x : N} (P : Polynomial ℤ) (hx : P.toLaurent • x = 0)
    (a : ℤ) (d : ℕ) :
    (∑ i ∈ range (d+P.natDegree), tailCoeff P.coeff d i • ((T (a+i) : R) • x)) +
      P.coeff P.natDegree • ((T (a + ((d + P.natDegree : ℕ) : ℤ)) : R) • x) = 0 := by
  rw [tail_sum P.coeff d P.natDegree (fun i t => t • ((T (a+i) : R) • x))
    (by simp)]
  let k := a + (d : ℤ)
  have h : (T k : R) • (P.toLaurent • x) = 0 := by rw [hx, smul_zero]
  have ep := congrArg (Polynomial.toLaurent (R := ℤ)) P.as_sum_range_C_mul_X_pow
  rw [ep, map_sum, sum_smul, smul_sum] at h
  have term (i : ℕ) :
      (T k : R) • (Polynomial.toLaurent (Polynomial.C (P.coeff i) * Polynomial.X ^ i) • x) =
        P.coeff i • ((T (a + ((d + i : ℕ) : ℤ)) : R) • x) := by
    rw [Polynomial.toLaurent_C_mul_X_pow, mul_smul, eq_intCast C,
      Int.cast_smul_eq_zsmul, smul_comm, ← mul_smul, ← T_add]
    simp only [k, Nat.cast_add, add_assoc]
  simp_rw [term] at h
  rw [sum_range_succ] at h
  exact h

private theorem small_budget (P : Polynomial ℤ) (d : ℕ) (w : ℕ → ℤ) (L : ℕ)
    (hw : (∑ i ∈ range (d + P.natDegree + 1), (w i).natAbs) ≤ L) :
    let n := d + P.natDegree
    let k := (w n).tdiv (P.coeff P.natDegree)
    (∑ i ∈ range n, (w i - k * tailCoeff P.coeff d i).natAbs) ≤
      L * (1 + ∑ i ∈ range P.natDegree, (P.coeff i).natAbs) := by
  intro n k
  rw [sum_range_succ] at hw
  have hk : k.natAbs ≤ L := by
    unfold k
    rw [Int.natAbs_tdiv]
    exact (Nat.div_le_self _ _).trans (Nat.le_of_add_left_le hw)
  calc
    _ ≤ ∑ i ∈ range n, ((w i).natAbs + k.natAbs * (tailCoeff P.coeff d i).natAbs) := by
      exact sum_le_sum fun i _ => (Int.natAbs_sub_le _ _).trans_eq
        (congrArg _ (Int.natAbs_mul _ _))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, tail_sum P.coeff d P.natDegree
        (fun _ t => t.natAbs) (by simp), mul_add, mul_one]
      exact Nat.add_le_add (Nat.le_of_add_right_le hw) (Nat.mul_le_mul_right _ hk)

/-- Truncate division toward zero, subtract the shifted multiple, and
remove the high site. The lower interval pays only a constant factor. -/
private theorem reduce_line {x : N} (P : Polynomial ℤ) (hn : P ≠ 0)
    (hx : P.toLaurent • x = 0) (a : ℤ) (d L : ℕ) {z : N}
    (hz : Line x a (d + P.natDegree + 1) L z) :
    ∃ r : ℤ, r.natAbs < P.leadingCoeff.natAbs ∧
    ∃ y, Line x a (d + P.natDegree)
      (L * (1 + ∑ i ∈ range P.natDegree, (P.coeff i).natAbs)) y ∧
      z = y + r • ((T (a + ((d + P.natDegree : ℕ) : ℤ)) : R) • x) := by
  obtain ⟨w, hw, rfl⟩ := hz
  let n := d + P.natDegree
  let c := P.coeff P.natDegree
  let k := (w n).tdiv c
  let r := (w n).tmod c
  let v (i : ℕ) := w i - k * tailCoeff P.coeff d i
  let f (i : ℕ) := (T (a + i) : R) • x
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hn)
  refine ⟨r, ?_, ∑ i ∈ range n, v i • f i, ⟨v, small_budget P d w L hw, rfl⟩, ?_⟩
  · exact (Int.natAbs_tmod _ _).trans_lt (Nat.mod_lt _ hc)
  · have he : k * c + r = w n := Int.tdiv_mul_add_tmod _ _
    have h := shifted_relation P hx a d
    change (∑ i ∈ range n, tailCoeff P.coeff d i • f i) + c • f n = 0 at h
    have hk := congrArg (fun y => k • y) h
    simp only [smul_add, smul_zero, smul_sum, ← mul_smul] at hk
    rw [sum_range_succ]
    change (∑ i ∈ range n, w i • f i) + w n • f n =
      (∑ i ∈ range n, v i • f i) + r • f n
    rw [← he, add_smul]
    simp only [v, sub_smul, sum_sub_distrib]
    rw [eq_neg_of_add_eq_zero_left hk]
    abel


private theorem low_sites (x : N) (a : ℤ) (m L : ℕ) :
    ∃ A : Finset N, A.card ≤ (1+2*L)^m ∧ ∀ z, Line x a m L z → z ∈ A := by
  classical
  let S := Icc (-(L : ℤ)) L
  let out (f : Fin m → S) := ∑ i, (f i).val • ((T (a + (i.val : ℤ)) : R) • x)
  refine ⟨univ.image out, card_image_le.trans ?_, ?_⟩
  · have e : S.card = 1 + 2 * L := by unfold S; rw [Int.card_Icc]; omega
    simp [e]
  · rintro _ ⟨w,h,rfl⟩
    have hw (i : Fin m) : w i ∈ S := by
      have hi := (single_le_sum (f := fun i => (w i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt)).trans h
      rw [show S = Icc (-(L : ℤ)) L from rfl, mem_Icc]
      omega
    exact mem_image.mpr ⟨fun i => ⟨_, hw i⟩, mem_univ _,
      Fin.sum_univ_eq_sum_range (fun i => w i • ((T (a + i) : R) • x)) m⟩

private def growth (P : Polynomial ℤ) := 1 + ∑ i ∈ range P.natDegree, (P.coeff i).natAbs

private def radix (P : Polynomial ℤ) := 2 * P.leadingCoeff.natAbs - 1

private theorem radix_pos {P : Polynomial ℤ} (hn : P ≠ 0) : 0 < radix P := by
  have hc := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hn)
  unfold radix; omega

/-- The raw count before absorbing growth of the q low coefficients into D. -/
private theorem polynomial_count {x : N} (P : Polynomial ℤ) (hn : P ≠ 0)
    (hx : P.toLaurent • x = 0) (a : ℤ) (m L : ℕ) :
    ∃ A : Finset N,
      A.card ≤ radix P ^ m * (1+2*L*growth P ^ m)^P.natDegree ∧
      ∀ z, Line x a m L z → z ∈ A := by
  classical
  have hg : 0 < growth P := by unfold growth; omega
  have low (n t : ℕ) (h : n ≤ P.natDegree) :
      ∃ A : Finset N, A.card ≤ radix P ^ n * (1+2*t*growth P ^ n)^P.natDegree ∧
      ∀ z, Line x a n t z → z ∈ A := by
    obtain ⟨A,ha,cover⟩ := low_sites x a n t
    refine ⟨A, ha.trans ?_, cover⟩
    exact le_trans (Nat.pow_le_pow_right (by omega : 0 < 1+2*t) h)
      (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_left
        (Nat.le_mul_of_pos_right _ (pow_pos hg _)) 1) _)
        (Nat.le_mul_of_pos_left _ (pow_pos (radix_pos hn) n)))
  induction m generalizing L with
  | zero => exact low _ _ (Nat.zero_le _)
  | succ m ih =>
    by_cases h : m+1 ≤ P.natDegree
    · exact low _ _ h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show P.natDegree ≤ m by omega)
    have me : m = d + P.natDegree := hd.trans (Nat.add_comm _ _)
    obtain ⟨A, ha, ca⟩ := ih (L * growth P)
    let c : ℤ := P.leadingCoeff.natAbs
    let S := Icc (1-c) (c-1)
    have hs : S.card = radix P := by
      unfold S radix c; rw [Int.card_Icc]; omega
    let out (p : N × ℤ) := p.1 + p.2 • ((T (a + m) : R) • x)
    refine ⟨(A ×ˢ S).image out, card_image_le.trans ?_, ?_⟩
    · rw [card_product, hs]
      refine le_trans (Nat.mul_le_mul_right _ ha) ?_
      rw [pow_succ, pow_succ, show 2 * (L * growth P) * growth P ^ m =
        2 * L * (growth P ^ m * growth P) by ring]
      exact le_of_eq (by ac_rfl)
    · intro z hz
      rw [me] at hz
      obtain ⟨r, hr, y, hy, he⟩ := reduce_line P hn hx a d L hz
      rw [← me] at hy he
      have hr' : r ∈ S := by
        unfold S c; rw [mem_Icc]; omega
      exact mem_image.mpr ⟨(y,r), mem_product.mpr ⟨ca _ hy, hr'⟩, he.symm⟩

private theorem absorb_growth (P : Polynomial ℤ) (m L : ℕ) (hm : 0 < m) :
    radix P ^ m * (1+2*L*growth P ^ m)^P.natDegree ≤
    (radix P * (2*growth P)^P.natDegree)^m * (1+L)^P.natDegree := by
  have hg : 0 < growth P := by unfold growth; omega
  have h2 : 2 ≤ 2^m := Nat.le_self_pow hm.ne' 2
  have he : 1 + 2 * L * growth P ^ m ≤ (2*growth P)^m * (1+L) := by
    rw [mul_pow, mul_add, mul_one, mul_right_comm 2 L]
    exact Nat.add_le_add (show 0 < 2^m * growth P ^ m by positivity) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  rw [mul_pow, mul_assoc (radix P ^ m), ← pow_mul, Nat.mul_comm P.natDegree m, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)

/-- The degree in Lemma 1 is exactly the degree after multiplying by
the chosen Laurent unit. This applies to every normalization. -/
theorem normalized_count (Q : R) (P : Polynomial ℤ) (hn : P ≠ 0)
    (t : ℤ) (hP : P.toLaurent = Q * T t) :
    ∃ D : ℕ, 1 ≤ D ∧
    ∀ (N : Type) [AddCommGroup N] [Module R N] (x : N), Q • x = 0 →
    ∀ (a : ℤ) (m L : ℕ), 0 < m →
      ∃ A : Finset N, A.card ≤ D^m * (1+L)^P.natDegree ∧ ∀ z, Line x a m L z → z ∈ A := by
  have hg : 0 < growth P := by unfold growth; omega
  refine ⟨radix P * (2*growth P)^P.natDegree,
    Nat.mul_pos (radix_pos hn) (pow_pos (by positivity) _), ?_⟩
  intro N _ _ x hx a m L hm
  have h : P.toLaurent • x = 0 := by
    rw [hP, mul_comm, mul_smul, hx, smul_zero]
  obtain ⟨A, ha, hc⟩ := polynomial_count P hn h a m L
  exact ⟨A, ha.trans (absorb_growth P m L hm), hc⟩

/-- Lemma 1 for every cyclic image of the quotient by Q. The bound is
uniform in the module, the killed generator and the interval. -/
theorem lemma1 (Q : R) (hQ : Q ≠ 0) :
    ∃ D q : ℕ, 1 ≤ D ∧
    ∀ (N : Type) [AddCommGroup N] [Module R N] (x : N), Q • x = 0 →
    ∀ (a : ℤ) (m L : ℕ), 0 < m →
      ∃ A : Finset N, A.card ≤ D^m * (1+L)^q ∧ ∀ z, Line x a m L z → z ∈ A := by
  obtain ⟨t,P,hP⟩ := exists_T_pow Q
  have hn : P ≠ 0 := Polynomial.toLaurent_ne_zero.mp
    (hP ▸ mul_ne_zero hQ (isUnit_T _).ne_zero)
  obtain ⟨D, hD, cov⟩ := normalized_count Q P hn t hP
  exact ⟨D, P.natDegree, hD, cov⟩

end LampSpeed.Strip
