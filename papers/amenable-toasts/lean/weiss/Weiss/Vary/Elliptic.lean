import FOne.Cost
import FOne.Spectral

/-! # Low eigenfunctions with a separate row budget

Adapted from `FOne.Elliptic`. The real row budget `M` is independent
of the number `m` of coordinates.

We diagonalize the averaged Laplacian and solve the equations for the summed
weights `S x y = ∑ i, Q x y i`. The corresponding eigenvalues are `a d = M * l d`.

For each input mode `b` and output mode `d`, `A b d` sums the squared forcing
coefficients over all directions. Parseval bounds its row sums by `1024 * M`.
Reversing edges gives the adjoint estimate on column sums, `512 * a d`.
The latter handles the kernel and controls the average cost of low modes.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

open FOne (Vec Skew ind weighted_basis)
namespace Weiss.Vary
namespace Elliptic

variable {V : Type*} [Fintype V] {m : ℕ}

private def lap (S : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, S x y * (f x - f y)

private def energy (S : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, S x y * (f x - f y) ^ 2

private theorem energy_eq {S : V → V → ℝ} (hs : ∀ x y, S x y = S y x) (f : V → ℝ) :
    energy S f = 2 * ∑ x, lap S f x * f x := by
  unfold energy lap
  simp_rw [sum_mul]
  rw [two_mul]
  conv_rhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [hs y x]
  ring

/-- Coefficients for a right hand side which already includes the vertex weight. -/
private def coeff (h : V → V → ℝ) (R : V → ℝ) (d : V) : ℝ :=
  ∑ x, h d x * R x

private theorem coeff_eq {w : V → ℝ} (hw : ∀ x, 0 < w x) (h : V → V → ℝ)
    (R : V → ℝ) (d : V) :
    (∑ x, w x * h d x * (R x / w x)) = coeff h R d := by
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm (w x), mul_assoc, mul_div_cancel₀ _ (hw x).ne']

/-- The inverse is taken on positive modes. The solve below verifies that the
right hand side has zero coefficients on the entire kernel. -/
private def potential (h : V → V → ℝ) (a R : V → ℝ) (x : V) : ℝ :=
  ∑ d, coeff h R d / a d * h d x

private theorem solve {S h : V → V → ℝ} {w a : V → ℝ} (hs : ∀ x y, S x y = S y x)
    (heig : ∀ d x, lap S (h d) x = a d * w x * h d x) (R : V → ℝ)
    (hrec : ∀ x, w x * (∑ d, coeff h R d * h d x) = R x)
    (hz : ∀ d, a d = 0 → coeff h R d = 0) :
    (∀ x, lap S (potential h a R) x = R x) ∧
      energy S (potential h a R) = 2 * ∑ d, (coeff h R d)^2 / a d := by
  have hk (d : V) : coeff h R d / a d * a d = coeff h R d := by
    by_cases hd : a d = 0
    · rw [hz d hd, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ hd
  have hsol (x : V) : lap S (potential h a R) x = R x := by
    calc
      _ = ∑ d, coeff h R d / a d * lap S (h d) x := by
        unfold lap potential
        simp_rw [← sum_sub_distrib, ← mul_sub, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun d _ => sum_congr rfl fun y _ => ?_
        rw [mul_left_comm]
      _ = w x * (∑ d, coeff h R d * h d x) := by
        rw [mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [heig, ← mul_assoc, ← mul_assoc, hk]
        ring
      _ = R x := hrec x
  refine ⟨hsol, ?_⟩
  rw [energy_eq hs]
  apply congrArg (fun v : ℝ => 2 * v)
  simp_rw [hsol, potential, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = coeff h R d / a d * coeff h R d := by
      conv_rhs =>
        rhs
        unfold coeff
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by ring

/-- Weighted Cauchy–Schwarz on a row of mass at most `w`. -/
private theorem row_bound {p u v : V → ℝ} {w : ℝ} (hw : 0 < w) (hn : ∀ y, 0 ≤ p y)
    (hr : (∑ y, p y) ≤ w) (hb : ∀ y, |u y| ≤ 16) :
    (∑ y, p y * u y * v y)^2 / w ≤ 256 * ∑ y, p y * v y ^ 2 := by
  let g (y : V) := 256 * (p y * v y ^ 2)
  have hg (y : V) : 0 ≤ g y := mul_nonneg (by norm_num) (mul_nonneg (hn y) (sq_nonneg _))
  apply (div_le_iff₀ hw).mpr
  calc
    _ ≤ (∑ y, p y) * ∑ y, g y := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun y _ => hn y) (fun y _ => hg y) ?_
      intro y _
      have hu : u y ^ 2 ≤ (16 : ℝ)^2 := sq_le_sq.mpr (by simpa using hb y)
      calc
        _ = (p y * v y)^2 * u y ^ 2 := by ring
        _ ≤ (p y * v y)^2 * 16 ^ 2 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
        _ = p y * g y := by
          unfold g
          ring
    _ ≤ w * ∑ y, g y := mul_le_mul_of_nonneg_right hr (sum_nonneg fun y _ => hg y)
    _ = _ := by
      rw [mul_comm w]
      simp only [g, mul_sum]

private def forcing (Q c : V → V → Vec m) (F : V → V → ℝ) (j : Fin m) (x : V) : ℝ :=
  ∑ y, Q x y j * c x y j * F x y

/-- The same row estimate and Parseval identity control the operator and its adjoint,
by choosing the sum or the difference of the endpoint values for `F`. -/
private theorem forcing_bound {w : V → ℝ} {h : V → V → ℝ} {Q c : V → V → Vec m}
    (hw : ∀ x, 0 < w x) (hn : ∀ x y i, 0 ≤ Q x y i)
    (hr : ∀ x i, (∑ y, Q x y i) ≤ w x) (hb : ∀ x y i, |c x y i| ≤ 16)
    (hpar : ∀ R : V → ℝ, (∑ d, (coeff h R d)^2) = ∑ x, R x ^ 2 / w x)
    (F : V → V → ℝ) :
    (∑ d, ∑ j, (coeff h (forcing Q c F j) d)^2) ≤
      256 * ∑ x, ∑ y, (∑ i, Q x y i) * F x y ^ 2 := by
  rw [sum_comm]
  simp_rw [hpar]
  calc
    _ ≤ ∑ j, ∑ x, 256 * ∑ y, Q x y j * F x y ^ 2 := by
      refine sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
      exact row_bound (p := fun y => Q x y j) (u := fun y => c x y j) (v := F x)
        (hw x) (fun y => hn x y j) (hr x j) (fun y => hb x y j)
    _ = _ := by
      simp_rw [← mul_sum]
      apply congrArg (fun v : ℝ => 256 * v)
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp_rw [sum_mul]

/-- The term at the far endpoint changes sign on reversing the edge. -/
private theorem adjoint {Q c : V → V → Vec m} (hs : ∀ x y i, Q x y i = Q y x i)
    (hc : Skew c) (h : V → V → ℝ) (b d : V) (j : Fin m) :
    coeff h (forcing Q c (fun x y => h b x + h b y) j) d =
      coeff h (forcing Q c (fun x y => h d x - h d y) j) b := by
  unfold coeff forcing
  simp_rw [mul_sum, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [sub_eq_add_neg]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  · rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hs y x j, hc y x j]
    ring

private theorem plus_bound {S : V → V → ℝ} {w : V → ℝ} {M : ℝ}
    (hn : ∀ x y, 0 ≤ S x y) (hs : ∀ x y, S x y = S y x)
    (hr : ∀ x, (∑ y, S x y) ≤ M * w x) (f : V → ℝ)
    (hunit : (∑ x, w x * f x ^ 2) = 1) :
    (∑ x, ∑ y, S x y * (f x + f y)^2) ≤ 4 * M := by
  have hleft : (∑ x, ∑ y, S x y * f x ^ 2) ≤ M := by
    calc
      _ ≤ ∑ x, (M * w x) * f x ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
      _ = M := by simp_rw [mul_assoc M, ← mul_sum, hunit, mul_one]
  calc
    _ ≤ ∑ x, ∑ y, 2 * (S x y * f x ^ 2 + S y x * f y ^ 2) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [hs y x, ← mul_add, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hn x y)
      nlinarith only [sq_nonneg (f x - f y)]
    _ = 4 * ∑ x, ∑ y, S x y * f x ^ 2 := by
      simp_rw [← mul_sum, sum_add_distrib]
      rw [sum_comm (f := fun x y => S y x * f y ^ 2)]
      ring
    _ ≤ 4 * M := mul_le_mul_of_nonneg_left hleft (by norm_num)

/-- Select a low input mode. For low output modes we sum over inputs first,
so the column estimate cancels the small eigenvalue in the denominator.
For high output modes the row estimate suffices for every input. -/
private theorem select_mode {M t : ℝ} (hM : 0 < M) (ht : 0 < t) (ht1 : t ≤ 1)
    {a : V → ℝ} (ha : ∀ d, 0 ≤ a d) (hz : ∃ d, a d = 0)
    {A : V → V → ℝ} (hn : ∀ b d, 0 ≤ A b d)
    (hrow : ∀ b, (∑ d, A b d) ≤ 1024 * M)
    (hcol : ∀ d, (∑ b, A b d) ≤ 512 * a d) :
    ∃ b, 2 * a b / M ≤ t ^ 2 ∧ 2 * (∑ d, A b d / a d) ≤ 5120 / t ^ 2 := by
  let η := M * t ^ 2 / 2
  have hη : 0 < η := by
    unfold η
    positivity
  let low := univ.filter fun d => a d ≤ η
  have hlow : low.Nonempty := by
    obtain ⟨d, hd⟩ := hz
    exact ⟨d, mem_filter.mpr ⟨mem_univ d, hd.le.trans hη.le⟩⟩
  have havg : (∑ b ∈ low, ∑ d ∈ low, A b d / a d) ≤ ∑ _b ∈ low, (512 : ℝ) := by
    rw [sum_comm]
    refine sum_le_sum fun d _ => ?_
    rw [← sum_div]
    apply div_le_of_le_mul₀ (ha d) (by norm_num)
    exact (sum_le_univ_sum_of_nonneg (fun b => hn b d)).trans (hcol d)
  obtain ⟨b, hb, hsmall⟩ := exists_le_of_sum_le hlow havg
  have hlarge : (∑ d ∈ lowᶜ, A b d / a d) ≤ 2048 / t ^ 2 := by
    calc
      _ ≤ (∑ d ∈ lowᶜ, A b d) / η := by
        rw [sum_div]
        refine sum_le_sum fun d hd => div_le_div_of_nonneg_left (hn b d) hη ?_
        exact le_of_not_ge fun h => (mem_compl.mp hd) (mem_filter.mpr ⟨mem_univ d, h⟩)
      _ ≤ 1024 * M / η := by
        apply div_le_div_of_nonneg_right _ hη.le
        exact (sum_le_univ_sum_of_nonneg (hn b)).trans (hrow b)
      _ = 2048 / t ^ 2 := by
        unfold η
        field_simp
        ring
  refine ⟨b, ?_, ?_⟩
  · have hcut : a b ≤ M * t ^ 2 / 2 := (mem_filter.mp hb).2
    apply (div_le_iff₀ hM).mpr
    linarith only [hcut]
  · rw [← sum_add_sum_compl low (fun d => A b d / a d)]
    calc
      _ ≤ 2 * (512 + 2048 / t ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsmall hlarge) zero_le_two
      _ ≤ 5120 / t ^ 2 := by
        have ht2 : 0 < t ^ 2 := pow_pos ht _
        apply (le_div_iff₀ ht2).mpr
        rw [mul_assoc, add_mul, div_mul_cancel₀ _ ht2.ne']
        nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]

/-- A zero eigenvalue forces every coefficient in its column to vanish, even if
the graph has several components. Solve each direction and sum its energy. -/
private theorem solve_family {S h : V → V → ℝ} {w a : V → ℝ} (hs : ∀ x y, S x y = S y x)
    (heig : ∀ d x, lap S (h d) x = a d * w x * h d x)
    (hrec : ∀ (R : V → ℝ) x, w x * (∑ d, coeff h R d * h d x) = R x)
    (R : V → Fin m → V → ℝ)
    (hcol : ∀ d, (∑ b, ∑ j, (coeff h (R b j) d)^2) ≤ 512 * a d) (b : V) :
    ∃ z : Fin m → V → ℝ, (∀ j x, lap S (z j) x = R b j x) ∧
      (∑ j, energy S (z j)) = 2 * ∑ d, (∑ j, (coeff h (R b j) d)^2) / a d := by
  have hzero (j : Fin m) (d : V) (hd : a d = 0) : coeff h (R b j) d = 0 := by
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    calc
      _ ≤ ∑ i, (coeff h (R b i) d)^2 :=
        single_le_sum (fun i _ => sq_nonneg _) (mem_univ j)
      _ ≤ ∑ e, ∑ i, (coeff h (R e i) d)^2 :=
        single_le_sum (f := fun e => ∑ i, (coeff h (R e i) d)^2)
          (fun e _ => sum_nonneg fun i _ => sq_nonneg _) (mem_univ b)
      _ ≤ 512 * a d := hcol d
      _ = 0 := by rw [hd, mul_zero]
  have hsol (j : Fin m) := solve hs heig (R b j) (hrec _) (hzero j)
  refine ⟨fun j => potential h a (R b j), fun j => (hsol j).1, ?_⟩
  simp_rw [fun j => (hsol j).2, ← mul_sum, sum_div]
  rw [sum_comm]

end Elliptic

open Elliptic in
/-- A unit low mode with simultaneous corrections of bounded total energy. -/
theorem low_test {V : Type*} [Fintype V] [Nonempty V] {m : ℕ} {M : ℝ} (hm : 0 < M)
    (w : V → ℝ) (Q c : V → V → Vec m)
    (hw : ∀ x, 0 < w x) (hn : ∀ x y i, 0 ≤ Q x y i)
    (hs : ∀ x y i, Q x y i = Q y x i)
    (hr : ∀ x i, (∑ y, Q x y i) ≤ w x)
    (hbudget : ∀ x, (∑ y, ∑ i, Q x y i) ≤ M * w x)
    (hc : Skew c) (hb : ∀ x y i, |c x y i| ≤ 16)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ (f : V → ℝ) (z : Fin m → V → ℝ),
      (∑ x, w x * f x ^ 2) = 1 ∧
      (∑ x, ∑ y, ((∑ i, Q x y i) / M) * (f x - f y)^2) ≤ t^2 ∧
      (∀ j x, (∑ y, (∑ i, Q x y i) * (z j x - z j y)) =
        ∑ y, Q x y j * c x y j * (f x + f y)) ∧
      (∑ j, ∑ x, ∑ y, (∑ i, Q x y i) * (z j x - z j y)^2) ≤ 100000 / t^2 := by
  let S (x y : V) := ∑ i, Q x y i
  have hSn (x y : V) : 0 ≤ S x y := sum_nonneg fun i _ => hn x y i
  have hSs (x y : V) : S x y = S y x := sum_congr rfl fun i _ => hs x y i
  have hSr (x : V) : (∑ y, S x y) ≤ M * w x := hbudget x
  -- Diagonalize the average, then express the equations using the sum S.
  obtain ⟨h, l, hl, he, ho, hu, hp, hz⟩ := weighted_basis w (fun x y => S x y / M) hw
    (fun x y => div_nonneg (hSn x y) hm.le) (fun x y => by rw [hSs x y])
  let a (d : V) := M * l d
  have ha (d : V) : 0 ≤ a d := mul_nonneg hm.le (hl d)
  have ha0 : ∃ d, a d = 0 := by
    obtain ⟨d, hd⟩ := hz inferInstance
    exact ⟨d, by simp only [a, hd, mul_zero]⟩
  have heig (d x : V) : lap S (h d) x = a d * w x * h d x := by
    have he' := he d x
    simp_rw [div_mul_eq_mul_div, ← sum_div] at he'
    rw [div_eq_iff hm.ne'] at he'
    unfold lap a
    rw [he']
    ring
  have hunit (b : V) : (∑ x, w x * h b x ^ 2) = 1 := by
    simpa only [ind, if_true, mul_assoc, ← sq] using ho b b
  have hen (d : V) : energy S (h d) = 2 * a d := by
    rw [energy_eq hSs]
    simp_rw [heig, mul_assoc, ← sq, ← mul_sum, hunit, mul_one]
  -- Divide a right hand side by w before applying reconstruction or Parseval.
  have hrec (R : V → ℝ) (x : V) : w x * (∑ d, coeff h R d * h d x) = R x := by
    have hu' := hu (fun y => R y / w y) x
    simp_rw [coeff_eq hw h R] at hu'
    rw [hu', mul_div_cancel₀ _ (hw x).ne']
  have hpar (R : V → ℝ) : (∑ d, (coeff h R d)^2) = ∑ x, R x ^ 2 / w x := by
    have hp' := hp (fun y => R y / w y)
    simp_rw [coeff_eq hw h R] at hp'
    rw [hp']
    refine sum_congr rfl fun x _ => ?_
    have hne := (hw x).ne'
    field_simp
  -- A b d collects all directions for input b and output d.
  let R (b : V) := forcing Q c (fun x y => h b x + h b y)
  let A (b d : V) := ∑ j, (coeff h (R b j) d)^2
  have hAn (b d : V) : 0 ≤ A b d := sum_nonneg fun j _ => sq_nonneg _
  have hrow (b : V) : (∑ d, A b d) ≤ 1024 * M := by
    calc
      _ ≤ 256 * ∑ x, ∑ y, S x y * (h b x + h b y)^2 :=
        forcing_bound hw hn hr hb hpar (fun x y => h b x + h b y)
      _ ≤ 256 * (4 * M) := mul_le_mul_of_nonneg_left
        (plus_bound hSn hSs hSr (h b) (hunit b)) (by norm_num)
      _ = _ := by ring
  have hcol (d : V) : (∑ b, A b d) ≤ 512 * a d := by
    unfold A R
    simp_rw [adjoint hs hc]
    calc
      _ ≤ 256 * energy S (h d) :=
        forcing_bound hw hn hr hb hpar (fun x y => h d x - h d y)
      _ = _ := by
        rw [hen]
        ring
  obtain ⟨b, hlow, hcost⟩ := select_mode hm ht ht1 ha ha0 hAn hrow hcol
  obtain ⟨z, hsol, htotal⟩ := solve_family hSs heig hrec R hcol b
  refine ⟨h b, z, hunit b, ?_, hsol, ?_⟩
  · simp_rw [div_mul_eq_mul_div, ← sum_div]
    change energy S (h b) / M ≤ t ^ 2
    rwa [hen]
  · change (∑ j, energy S (z j)) ≤ 100000 / t ^ 2
    rw [htotal]
    exact hcost.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

end Weiss.Vary
