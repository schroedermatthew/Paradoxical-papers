import FOne.Base
import Mathlib.Analysis.Matrix.Spectrum

/-! # Spectral decomposition for a finite weighted Laplacian -/

set_option autoImplicit false
noncomputable section
open Finset
open scoped RealInnerProductSpace

namespace FOne

/-- Symmetrize the Laplacian pairing by reversing the two ends of every edge. -/
private theorem spectral_pairing {V : Type*} [Fintype V] (q : V → V → ℝ)
    (hs : ∀ x y, q x y = q y x) (f g : V → ℝ) :
    2 * (∑ x, (∑ y, q x y * (f x - f y)) * g x) =
      ∑ x, ∑ y, q x y * (f x - f y) * (g x - g y) := by
  simp_rw [sum_mul]
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [hs y x]
  ring

open Matrix in
/-- Conjugate the combinatorial Laplacian by the diagonal with entries `1 / r x`,
where `r x` is the square root of the vertex weight. -/
private theorem spectral_diagonalize {V : Type*} [Fintype V] (w r : V → ℝ)
    (q : V → V → ℝ) (hr : ∀ x, r x * r x = w x) (hr0 : ∀ x, r x ≠ 0)
    (hs : ∀ x y, q x y = q y x) :
    ∃ (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (h : V → V → ℝ) (l : V → ℝ),
      (∀ d x, r x * h d x = b d x) ∧
      (∀ d x, (∑ y, q x y * (h d x - h d y)) = l d * w x * h d x) := by
  classical
  let L := diagonal (fun x => ∑ y, q x y) - Matrix.of q
  let D := diagonal (fun x => (r x)⁻¹)
  have hQ : (Matrix.of q).IsHermitian := by
    apply IsHermitian.ext
    intro x y
    rw [star_trivial]
    exact hs y x
  have hL : L.IsHermitian := (isHermitian_diagonal _).sub hQ
  have hD : D.IsHermitian := isHermitian_diagonal _
  have hA : (D * L * D).IsHermitian := by
    simpa only [hD.eq] using isHermitian_conjTranspose_mul_mul D hL
  let b := hA.eigenvectorBasis
  let h : V → V → ℝ := fun d => D *ᵥ ⇑(b d)
  have hb (d x : V) : r x * h d x = b d x := by
    dsimp only [h, D]
    rw [mulVec_diagonal, mul_inv_cancel_left₀ (hr0 x)]
  have hLf (f : V → ℝ) (x : V) :
      (L *ᵥ f) x = ∑ y, q x y * (f x - f y) := by
    dsimp only [L]
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_apply_eq_sum, sum_mul,
      ← sum_sub_distrib]
    simp only [Matrix.of_apply, mul_sub]
  refine ⟨b, h, hA.eigenvalues, hb, ?_⟩
  intro d x
  have hx := congrFun (hA.mulVec_eigenvectorBasis d) x
  rw [← mulVec_mulVec, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul] at hx
  change (D *ᵥ (L *ᵥ h d)) x = hA.eigenvalues d * b d x at hx
  rw [mulVec_diagonal, hLf] at hx
  calc
    _ = r x * (hA.eigenvalues d * b d x) := by
      rw [← hx, mul_inv_cancel_left₀ (hr0 x)]
    _ = _ := by
      rw [← hb, ← hr]
      ring

/-- A complete orthonormal eigenbasis in the vertex-weighted inner product. -/
theorem weighted_basis {V : Type*} [Fintype V] (w : V → ℝ) (q : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hn : ∀ x y, 0 ≤ q x y) (hs : ∀ x y, q x y = q y x) :
    ∃ (h : V → V → ℝ) (l : V → ℝ),
      (∀ d, 0 ≤ l d) ∧
      (∀ d x, (∑ y, q x y * (h d x - h d y)) = l d * w x * h d x) ∧
      (∀ d e, (∑ x, w x * h d x * h e x) = ind (d = e)) ∧
      (∀ (f : V → ℝ) x, (∑ d, (∑ y, w y * h d y * f y) * h d x) = f x) ∧
      (∀ f : V → ℝ, (∑ d, (∑ y, w y * h d y * f y)^2) = ∑ x, w x * (f x)^2) ∧
      (Nonempty V → ∃ d, l d = 0) := by
  classical
  let r := fun x => Real.sqrt (w x)
  have hr (x : V) : r x * r x = w x := Real.mul_self_sqrt (hw x).le
  have hr0 (x : V) : r x ≠ 0 := (Real.sqrt_pos.mpr (hw x)).ne'
  obtain ⟨b, h, l, hb, heig⟩ := spectral_diagonalize w r q hr hr0 hs
  -- Multiplication by the square root of the weight preserves inner products.
  let scale : (V → ℝ) → EuclideanSpace ℝ V := fun f => WithLp.toLp 2 (fun x => r x * f x)
  have hscale (d : V) : scale (h d) = b d := PiLp.ext (hb d)
  have hinner (f g : V → ℝ) : ⟪scale f, scale g⟫ = ∑ x, w x * f x * g x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine sum_congr rfl fun x _ => ?_
    change r x * g x * (r x * f x) = w x * f x * g x
    rw [← hr]
    ring
  have hcoeff (f : V → ℝ) (d : V) :
      (∑ x, w x * h d x * f x) = ⟪b d, scale f⟫ := by
    rw [← hinner, hscale]
  have horth (d e : V) : (∑ x, w x * h d x * h e x) = ind (d = e) := by
    rw [hcoeff, hscale, b.inner_eq_ite]
    rfl
  have hrecon (f : V → ℝ) (x : V) :
      (∑ d, (∑ y, w y * h d y * f y) * h d x) = f x := by
    apply mul_left_cancel₀ (hr0 x)
    rw [mul_sum]
    calc
      _ = ∑ d, ⟪b d, scale f⟫ * b d x := by
        refine sum_congr rfl fun d _ => ?_
        rw [mul_left_comm, hb, hcoeff]
      _ = _ := by
        have hx := congrArg (fun v : EuclideanSpace ℝ V => v x) (b.sum_repr' (scale f))
        simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hx
  have hpair (d : V) (f : V → ℝ) :
      2 * (l d * ∑ x, w x * h d x * f x) =
        ∑ x, ∑ y, q x y * (h d x - h d y) * (f x - f y) := by
    rw [← spectral_pairing q hs]
    simp_rw [heig, mul_sum, mul_assoc]
  refine ⟨h, l, ?_, heig, horth, hrecon, ?_, ?_⟩
  · intro d
    have henergy := hpair d (h d)
    rw [horth, show ind (d = d) = 1 by simp [ind], mul_one] at henergy
    have hpos : 0 ≤ 2 * l d := by
      rw [henergy]
      refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
      rw [mul_assoc, ← sq]
      exact mul_nonneg (hn x y) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hpos zero_lt_two
  · intro f
    simp_rw [hcoeff]
    rw [b.sum_sq_inner_right, ← real_inner_self_eq_norm_sq, hinner]
    simp only [pow_two, mul_assoc]
  · rintro ⟨x⟩
    -- Some coefficient of the constant function is nonzero.
    obtain ⟨d, _, hd⟩ := exists_ne_zero_of_sum_ne_zero
      ((hrecon (fun _ => 1) x).trans_ne one_ne_zero)
    have hz := hpair d (fun _ => 1)
    simp only [sub_self, mul_zero, sum_const_zero] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_left two_ne_zero
    exact ⟨d, (mul_eq_zero.mp hz').resolve_right (left_ne_zero_of_mul hd)⟩

end FOne
