import FOne.Cost
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # Second derivatives along real lines

A jet records the value and first two derivatives at zero. Its first
derivative is defined everywhere, but only needs a derivative at zero.
-/

set_option autoImplicit false
open scoped Classical Topology
open Filter

namespace FOne

/-- The value, first derivative and second derivative of `f` at zero. -/
structure Jet (f : ℝ → ℝ) (v d e : ℝ) : Prop where
  val : f 0 = v
  has : ∃ g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧ g 0 = d ∧ HasDerivAt g e 0

namespace Jet

variable {f g : ℝ → ℝ} {x y a b c d : ℝ}

theorem hasDerivAt (h : Jet f x a b) : HasDerivAt f a 0 := by
  obtain ⟨f', hf, rfl, _⟩ := h.has
  exact hf 0

theorem hasDerivAt_deriv (h : Jet f x a b) : HasDerivAt (deriv f) b 0 := by
  obtain ⟨f', hf, _, hf'⟩ := h.has
  rwa [show deriv f = f' from funext fun t => (hf t).deriv]

theorem const (x : ℝ) : Jet (fun _ => x) x 0 0 :=
  ⟨rfl, fun _ => 0, fun t => hasDerivAt_const t x, rfl, hasDerivAt_const _ _⟩

theorem id : Jet (fun t => t) 0 1 0 :=
  ⟨rfl, fun _ => 1, hasDerivAt_id', rfl, hasDerivAt_const _ _⟩

theorem add (h : Jet f x a b) (k : Jet g y c d) :
    Jet (fun t => f t + g t) (x + y) (a + c) (b + d) := by
  obtain ⟨rfl, f', hf, rfl, hf'⟩ := h
  obtain ⟨rfl, g', hg, rfl, hg'⟩ := k
  exact ⟨rfl, fun t => f' t + g' t, fun t => (hf t).fun_add (hg t), rfl, hf'.fun_add hg'⟩

theorem sub (h : Jet f x a b) (k : Jet g y c d) :
    Jet (fun t => f t - g t) (x - y) (a - c) (b - d) := by
  obtain ⟨rfl, f', hf, rfl, hf'⟩ := h
  obtain ⟨rfl, g', hg, rfl, hg'⟩ := k
  exact ⟨rfl, fun t => f' t - g' t, fun t => (hf t).fun_sub (hg t), rfl, hf'.fun_sub hg'⟩

theorem neg (h : Jet f x a b) : Jet (fun t => -f t) (-x) (-a) (-b) := by
  obtain ⟨rfl, f', hf, rfl, hf'⟩ := h
  exact ⟨rfl, fun t => -f' t, fun t => (hf t).fun_neg, rfl, hf'.fun_neg⟩

theorem mul (h : Jet f x a b) (k : Jet g y c d) :
    Jet (fun t => f t * g t) (x * y) (a * y + x * c) (b * y + 2 * a * c + x * d) := by
  obtain ⟨rfl, f', hf, rfl, hf'⟩ := h
  obtain ⟨rfl, g', hg, rfl, hg'⟩ := k
  refine ⟨rfl, fun t => f' t * g t + f t * g' t, fun t => (hf t).fun_mul (hg t), rfl, ?_⟩
  exact ((hf'.fun_mul (hg 0)).fun_add ((hf 0).fun_mul hg')).congr_deriv (by ring)

theorem div_const (h : Jet f x a b) (r : ℝ) :
    Jet (fun t => f t / r) (x / r) (a / r) (b / r) := by
  obtain ⟨rfl, f', hf, rfl, hf'⟩ := h
  exact ⟨rfl, fun t => f' t / r, fun t => (hf t).div_const r, rfl, hf'.div_const r⟩

theorem sq (h : Jet f x a b) :
    Jet (fun t => f t ^ 2) (x ^ 2) (2 * x * a) (2 * a ^ 2 + 2 * x * b) := by
  rw [show 2 * x * a = a * x + x * a by ring,
      show 2 * a ^ 2 + 2 * x * b = b * x + 2 * a * a + x * b by ring]
  simpa only [pow_two] using h.mul h

/-- Chain rule for an outer function with a second derivative at `x`. -/
theorem comp {φ φ' : ℝ → ℝ} {z : ℝ} (h : Jet f x a b)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' z x) :
    Jet (fun t => φ (f t)) (φ x) (φ' x * a) (z * a ^ 2 + φ' x * b) := by
  obtain ⟨rfl, f', hf, rfl, hf'⟩ := h
  refine ⟨rfl, fun t => φ' (f t) * f' t, fun t => (hφ _).comp t (hf t), rfl, ?_⟩
  refine ((hφ'.comp 0 (hf 0)).fun_mul hf').congr_deriv ?_
  simp only [Function.comp_apply, pow_two, mul_assoc]

theorem exp (h : Jet f x a b) :
    Jet (fun t => Real.exp (f t)) (Real.exp x) (Real.exp x * a)
      (Real.exp x * (a ^ 2 + b)) := by
  rw [mul_add]
  exact h.comp Real.hasDerivAt_exp (Real.hasDerivAt_exp x)

theorem cos (h : Jet f x a b) :
    Jet (fun t => Real.cos (f t)) (Real.cos x) (-Real.sin x * a)
      (-Real.cos x * a ^ 2 - Real.sin x * b) := by
  simpa only [sub_eq_add_neg, neg_mul] using
    h.comp (φ' := fun t => -Real.sin t) Real.hasDerivAt_cos (Real.hasDerivAt_sin x).fun_neg

/-- Composing with the positive part preserves this derivative formula
when the two one-sided derivatives agree at zero. -/
private theorem hasDerivAt_max_zero {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hzero : φ' 0 = 0) (t : ℝ) :
    HasDerivAt (fun u => φ (max u 0)) (φ' (max t 0)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, hzero]
    apply (hasDerivAt_const t (φ 0)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with u hu
    rw [max_eq_right hu.le]
  · rw [max_self, hzero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · exact (hasDerivAt_const 0 (φ 0)).hasDerivWithinAt.congr
        (fun u hu => by rw [max_eq_right hu]) (by rw [max_self])
    · exact ((hφ 0).congr_deriv hzero).hasDerivWithinAt.congr
        (fun u hu => by rw [max_eq_left hu]) (by rw [max_self])
  · rw [max_eq_left ht.le]
    apply (hφ t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [max_eq_left hu.le]

theorem cube (h : Jet f x a b) :
    Jet (fun t => (max (f t) 0) ^ 3) ((max x 0) ^ 3) (3 * (max x 0) ^ 2 * a)
      (6 * max x 0 * a ^ 2 + 3 * (max x 0) ^ 2 * b) := by
  have hc (t : ℝ) : HasDerivAt (fun u => (max u 0) ^ 3) (3 * (max t 0) ^ 2) t := by
    simpa using hasDerivAt_max_zero (φ' := fun u => (↑(3 : ℕ) : ℝ) * u ^ (3 - 1 : ℕ))
      (hasDerivAt_pow 3) (by norm_num) t
  have hs : HasDerivAt (fun u => (max u 0) ^ 2) (2 * max x 0) x := by
    simpa using hasDerivAt_max_zero (φ' := fun u => (↑(2 : ℕ) : ℝ) * u ^ (2 - 1 : ℕ))
      (hasDerivAt_pow 2) (by norm_num) x
  exact h.comp (φ' := fun t => 3 * (max t 0) ^ 2) hc
    ((hs.const_mul 3).congr_deriv (show 3 * (2 * max x 0) = 6 * max x 0 by ring))

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {v d e : ι → ℝ}
    (h : ∀ i ∈ s, Jet (F i) (v i) (d i) (e i)) :
    Jet (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, v i) (∑ i ∈ s, d i) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A negative second derivative at a minimum would also give a local
maximum. Then the function would be locally constant, a contradiction. -/
theorem localMin (h : Jet f x a b) (hmin : IsLocalMin f 0) : a = 0 ∧ 0 ≤ b := by
  refine ⟨hmin.hasDerivAt_eq_zero h.hasDerivAt, ?_⟩
  have hdd := h.hasDerivAt_deriv.deriv
  by_contra! hb
  have hmax := isLocalMax_of_deriv_deriv_neg (hdd.trans_lt hb) hmin.deriv_eq_zero
    h.hasDerivAt.continuousAt
  have heq : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hmin, hmax] with t ht ht'
    exact le_antisymm ht' ht
  have hz : deriv (deriv f) 0 = 0 := by
    rw [heq.deriv.deriv_eq, deriv_const', deriv_const]
  exact hb.ne (hdd.symm.trans hz)

theorem rightMin (h : Jet f x a b) (hmin : IsLocalMinOn f (Set.Ici 0) 0) : 0 ≤ a := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h.hasDerivAt).2
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t := nhdsWithin_mono 0 Set.Ioi_subset_Ici_self hmin
  filter_upwards [hm, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'.le)

end Jet
end FOne
