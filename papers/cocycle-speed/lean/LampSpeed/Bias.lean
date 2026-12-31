import LampSpeed.Moment

/-! Section 4. Removing the auxiliary lamp writes from the drift bound. -/

open MeasureTheory
open LampSpeed.Strip LampSpeed.Wreath
noncomputable section
namespace LampSpeed.Transport

private lemma cancel_multiple (c a : ℝ) (ha : a ≠ 0) :
    ∃ m : ℤ, |c + m * a| ≤ |a| := by
  let y := -c / a
  refine ⟨⌊y⌋, ?_⟩
  have he : c + ↑⌊y⌋ * a = (↑⌊y⌋ - y) * a := by
    rw [sub_mul, show y * a = -c from div_mul_cancel₀ _ ha]
    ring
  have he' : |(⌊y⌋ : ℝ) - y| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y], by linarith [Int.floor_le y]⟩
  rw [he, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) he'

variable {M N X : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [MeasurableSpace X] [MulAction (Wreath M) X] {μ : Measure X}
    (t : Transport (Wreath M) N μ) (w : NormData N) (hm : t.Moment w)

private abbrev Writes (r n : ℕ) := Fin r ⊕ (Unit ⊕ Fin (n+1))

private def padded {M : Type} [Zero M] {r : ℕ} (z : Fin r → M) (n : ℕ) (y : M) :
    Writes r n → M := Sum.elim z (Sum.elim (fun _ => y) (fun _ => 0))

private lemma padded_full {M : Type} [AddCommGroup M] {r : ℕ} (z : Fin r → M) (n : ℕ) (y : M) :
    Full (padded z n y) z :=
  ⟨⟨.inr (.inr 0), rfl⟩, fun j => ⟨.inl j, rfl⟩⟩

include hm

private lemma scaled_drift {r : ℕ} (z : Fin r → M) (n : ℕ) (m : ℤ) (x : M) :
    (Fintype.card (Writes r n) : ℝ) * t.drift (padded z n (m • x)) =
      ((Fintype.card (Writes r n) : ℝ) * t.mean tau + ∑ j, t.mean (put (z j))) +
        m * t.mean (put x) := by
  have hz : t.mean (put (m • x)) = m * t.mean (put x) := by
    change t.lampMean w hm (m • x) = m * t.lampMean w hm x
    rw [map_zsmul, zsmul_eq_mul]
  have hD : (Fintype.card (Writes r n) : ℝ) ≠ 0 := by positivity
  rw [drift, mul_add, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  simp [Writes, Fintype.sum_sum_type, padded, hz, t.mean_one, add_assoc]

/-- One corrective write and arbitrarily many zeros preserve the required
support. If a lamp had nonzero mean, they would make the drift arbitrarily
small even with all the specified writes present. -/
theorem remove_bias {k b r : ℕ} (hk : 0 < k) (z : Fin r → M)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (Z : I → M),
      Full Z z → (k : ℝ) ≤ b * |t.drift Z|) :
    (∀ g, t.mean g = t.mean tau * g.ht) ∧ (k : ℝ) ≤ b * |t.mean tau| := by
  have hzero (x : M) : t.mean (put x) = 0 := by
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_gt ((b : ℝ) * |t.mean (put x)|)
    let D := (Fintype.card (Writes r n) : ℝ)
    have hD : (n : ℝ) < D := by
      unfold D Writes
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      exact_mod_cast (show n < r + (1 + (n + 1)) by omega)
    obtain ⟨m, hm'⟩ := cancel_multiple (D * t.mean tau + ∑ j, t.mean (put (z j)))
      (t.mean (put x)) hx
    rw [← t.scaled_drift w hm z n m x] at hm'
    have h₁ := h (Writes r n) _ (padded_full z n (m • x))
    have h₂ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hD' : 0 ≤ D := (Nat.cast_nonneg _)
    apply (hn.trans hD).not_ge
    calc
      D ≤ D * (k : ℝ) := le_mul_of_one_le_right hD' h₂
      _ ≤ D * (b * |t.drift (padded z n (m • x))|) := mul_le_mul_of_nonneg_left h₁ hD'
      _ = b * |D * t.drift (padded z n (m • x))| := by
        rw [abs_mul, abs_of_nonneg hD', mul_left_comm]
      _ ≤ b * |t.mean (put x)| := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)
  constructor
  · intro g
    calc
      t.mean g = t.mean (put g.lamp * up g.ht) := congrArg t.mean (factor g)
      _ = t.mean tau * g.ht := by
        rw [t.mean_mul w hm, hzero, zero_add, t.mean_shift w hm]
  · simpa only [drift, hzero, Finset.sum_const_zero, mul_zero, add_zero] using
      h (Writes r 0) _ (padded_full z 0 0)

end LampSpeed.Transport
