import LampSpeed.Words

/-! Section 2. The printed statement of Lemma 2 uses words staying
in an interval. Record the height tests on successive right multiplications
and count only the lamp writes. -/

open Finset LaurentPolynomial LampSpeed.Strip
noncomputable section
namespace LampSpeed.Wreath

variable {N : Type} [AddCommGroup N] [Module R N] {r b : ℕ}

/-- A right-reading word from the identity with i writes. Every shift
checks its new height. The old endpoint is unchanged by a write. -/
inductive InStrip (gen : Fin r → N) (a : ℤ) (m : ℕ) : Wreath N → ℕ → Prop
  | start (lo : a ≤ 0) (hi : 0 < a + m) : InStrip gen a m 1 0
  | step {g i} (t : ℤ) (unit : t.natAbs = 1) (prev : InStrip gen a m g i)
      (lo : a ≤ g.ht + t) (hi : g.ht + t < a+m) : InStrip gen a m (g * up t) i
  | write {g i} (j : Fin r) (t : ℤ) (unit : t.natAbs = 1) (prev : InStrip gen a m g i) :
      InStrip gen a m (g * put (t • gen j)) (i+1)

theorem InStrip.certificate {gen : Fin r → N} {a : ℤ} {m i : ℕ} {g : Wreath N}
    (hw : InStrip gen a m g i) :
    a ≤ g.ht ∧ g.ht < a+m ∧ Written gen a m i g.lamp := by
  induction hw with
  | start lo hi => exact ⟨lo, hi, Written.zero _ _ _ _⟩
  | step t _ _ lo hi ih =>
    refine ⟨lo, hi, ?_⟩
    simpa [up] using ih.2.2
  | @write g i j t unit _ ih =>
    obtain ⟨lo, hi, w⟩ := ih
    have hs := Written.single gen a m _ j t lo hi
    rw [unit, smul_comm t (T g.ht : R)] at hs
    exact ⟨by simpa [put] using lo, by simpa [put] using hi, w.add hs⟩

/-- Appending a word of length n keeps the path in the strip if the strip
contains all heights within distance n of the present one. -/
theorem InStrip.append {gen : Fin r → N} {a : ℤ} {m i n : ℕ} {g x : Wreath N}
    (hw : InStrip gen a m g i) (hx : Word gen x n)
    (lo : a ≤ g.ht - n) (hi : g.ht + n < a+m) :
    ∃ j ≤ n, InStrip gen a m (g*x) (i+j) := by
  induction hx generalizing g i with
  | empty => exact ⟨0, le_rfl, by simpa using hw⟩
  | forward => exact ⟨0, Nat.zero_le _, hw.step 1 rfl (by omega) (by omega)⟩
  | backward =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    have h := hw.step (-1) rfl (by omega) (by omega)
    rwa [up_neg] at h
  | write j => exact ⟨1, le_rfl, by simpa using hw.write j 1 rfl⟩
  | erase j => exact ⟨1, le_rfl, by simpa using hw.write j (-1) rfl⟩
  | append h _ ih ik =>
    have hb := h.height
    obtain ⟨j, hj, w⟩ := ih hw (by omega) (by omega)
    obtain ⟨l, hl, w⟩ := ik w (by rw [mul_ht]; omega) (by rw [mul_ht]; omega)
    exact ⟨j+l, Nat.add_le_add hj hl, by rwa [← mul_assoc, ← Nat.add_assoc]⟩

/-- A single finite cover for all words in this strip, with no bound
on the number of shifts. -/
theorem lemma2_words [Module.Finite R N] (gen : Fin r → N) (hrank : rank N = b) :
    ∃ c D q : ℕ, 1 ≤ c ∧ 1 ≤ D ∧ ∀ (a : ℤ) (m L : ℕ), 0 < m →
      ∃ F : Finset (Wreath N),
        F.card ≤ m * (2^(m+2*c) * Nat.choose (c*L + (m+2*c)) (m+2*c))^b *
          D^m * (1+L)^q ∧
        ∀ g i, InStrip gen a m g i → i ≤ L → g ∈ F := by
  classical
  obtain ⟨c, D, q, hc, hD, cov⟩ := lemma2 gen hrank
  refine ⟨c, D, q, hc, hD, ?_⟩
  intro a m L hm
  obtain ⟨F, hF, hit⟩ := cov a m L hm
  refine ⟨F.image (fun t => Wreath.mk t.1 t.2), card_image_le.trans hF, ?_⟩
  intro g i h hi
  obtain ⟨hl,hu,hw⟩ := h.certificate
  exact mem_image.mpr ⟨_, hit _ _ hl hu (hw.mono hi), rfl⟩

end LampSpeed.Wreath
