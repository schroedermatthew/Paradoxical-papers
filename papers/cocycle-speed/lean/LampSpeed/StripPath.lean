import LampSpeed.StripWords
import LampSpeed.StripExamples
import LampSpeed.Rates

/-! §4. Inverse factors concatenate in chronological order. A single strip
independent of the path contains the resulting word for every passing path. -/

open Finset LaurentPolynomial LampSpeed.Strip
noncomputable section
namespace LampSpeed

def stripStart (n : ℕ) (d ε : ℝ) : ℤ := ⌊min 0 (-(n:ℝ)*d) - 2*ε*n⌋

private lemma nominal {i n : ℕ} (hi : i ≤ n) (d : ℝ) :
    min 0 (-(n:ℝ)*d) ≤ -(i:ℝ)*d ∧
      -(i:ℝ)*d ≤ min 0 (-(n:ℝ)*d) + |d| * n := by
  have h : (i : ℝ) ≤ n := by exact_mod_cast hi
  rcases le_total 0 d with hd | hd
  · have h0 : -(n:ℝ)*d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) hd
    rw [min_eq_right h0, abs_of_nonneg hd]
    constructor
    · exact mul_le_mul_of_nonneg_right (neg_le_neg h) hd
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd]
  · have h0 : 0 ≤ -(n:ℝ)*d := mul_nonneg_of_nonpos_of_nonpos (by simp) hd
    rw [min_eq_left h0, abs_of_nonpos hd]
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos (by simp) hd
    · linarith [mul_le_mul_of_nonpos_right h hd]

/-- The endpoint at time i and every prefix of a word of length l from
it fit into the same integer interval. This includes i=n with l=0. -/
lemma near_line {i n l : ℕ} {h : ℤ} {d ε : ℝ} (hi : i ≤ n)
    (hh : |(h : ℝ) - i*d| ≤ ε*n) (hl : (l : ℝ) ≤ ε*n) :
    stripStart n d ε ≤ -h - l ∧
      -h + l < stripStart n d ε + width (|d| + 4*ε) n := by
  obtain ⟨hn, hp⟩ := nominal hi d
  obtain ⟨h₁, h₂⟩ := abs_le.mp hh
  have hs := Int.floor_le (min 0 (-(n:ℝ)*d) - 2*ε*n)
  have ht := Int.lt_floor_add_one (min 0 (-(n:ℝ)*d) - 2*ε*n)
  have hw := width_ge (|d|+4*ε) n
  unfold stripStart
  constructor
  · exact_mod_cast (show (⌊min 0 (-(n:ℝ)*d) - 2*ε*n⌋ : ℤ) ≤ -(h : ℝ) - l by
      linarith only [hn, h₂, hl, hs])
  · exact_mod_cast (show -(h : ℝ) + l <
      (⌊min 0 (-(n:ℝ)*d) - 2*ε*n⌋ : ℤ) + (width (|d|+4*ε) n : ℝ) by
        linarith only [hp, h₁, hl, ht, hw])

variable {N : Type} [AddCommGroup N] [Module R N] {r b : ℕ}

open Wreath

/-- The shortest words of the inverse factors, written one after another, stay
in the common strip. Their writes number at most the sum of the lengths. -/
theorem path_word (gen : Fin r → N) (hg : Submodule.span R (Set.range gen) = ⊤)
    (n B : ℕ) (d ε : ℝ) (hε : 0 < ε)
    (p : ℕ → Wreath N) (h0 : p 0 = 1)
    (hheight : ∀ i ≤ n, |((p i).ht : ℝ) - i*d| ≤ ε*n)
    (hc : ∀ i < n, (length gen hg (p (i+1) * (p i)⁻¹) : ℝ) ≤ ε*n)
    (hs : (∑ i ∈ range n, (length gen hg (p (i+1) * (p i)⁻¹) : ℝ)) ≤ (B:ℝ)) :
    ∃ L ≤ B, InStrip gen (stripStart n d ε) (width (|d| + 4*ε) n) (p n)⁻¹ L := by
  let cost (i : ℕ) := length gen hg (p (i+1) * (p i)⁻¹)
  have path (j : ℕ) (hj : j ≤ n) : ∃ L ≤ ∑ i ∈ range j, cost i,
      InStrip gen (stripStart n d ε) (width (|d| + 4*ε) n) (p j)⁻¹ L := by
    induction j with
    | zero =>
      have h := near_line (l := 0) hj (hheight 0 hj) (by simp; positivity)
      simp only [h0, one_ht, Nat.cast_zero, neg_zero, sub_zero, add_zero] at h
      exact ⟨0, Nat.zero_le _, by rw [h0, inv_one]; exact .start h.1 h.2⟩
    | succ i ih =>
      have hi : i ≤ n := Nat.le_of_succ_le hj
      obtain ⟨L, hL, w⟩ := ih hi
      have hu := near_line hi (hheight i hi) (hc i hj)
      obtain ⟨l, hl, w⟩ := w.append (shortest gen hg (p (i+1) * (p i)⁻¹)).reverse hu.1 hu.2
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_left] at w
      exact ⟨L+l, by rw [sum_range_succ]; exact Nat.add_le_add hL hl, w⟩
  obtain ⟨L, hL, w⟩ := path n le_rfl
  have budget : (∑ i ∈ range n, cost i) ≤ B := by unfold cost; exact_mod_cast hs
  exact ⟨L, hL.trans budget, w⟩

/-- Section 4. Count the inverse endpoints by Lemma 2, then invert the cover.
The constants are independent of the sample length, budget and mean. -/
theorem path_capacity [Module.Finite R N] (gen : Fin r → N)
    (hg : Submodule.span R (Set.range gen) = ⊤) (hrank : rank N = b) :
    ∃ c D q : ℕ, 1 ≤ c ∧ 1 ≤ D ∧ ∀ (n B : ℕ) (d ε : ℝ), 0 < ε →
      ∃ F : Finset (Wreath N), F.card ≤ capacity b c D q (width (|d|+4*ε) n) B ∧
        ∀ p : ℕ → Wreath N, p 0 = 1 →
        (∀ i ≤ n, |((p i).ht : ℝ) - i*d| ≤ ε*n) →
        (∀ i < n, (length gen hg (p (i+1) * (p i)⁻¹) : ℝ) ≤ ε*n) →
        (∑ i ∈ range n, (length gen hg (p (i+1) * (p i)⁻¹) : ℝ)) ≤ (B:ℝ) → p n ∈ F := by
  classical
  obtain ⟨c,D,q,hc,hD,H⟩ := lemma2_words gen hrank
  refine ⟨c,D,q,hc,hD,?_⟩
  intro n B d ε hε
  obtain ⟨A,hA,cover⟩ := H (stripStart n d ε) (width (|d|+4*ε) n) B (width_pos _ _)
  refine ⟨A.image (·⁻¹), card_image_le.trans hA, ?_⟩
  intro p h0 hheight hstep hsum
  obtain ⟨L,hL,w⟩ := path_word gen hg n B d ε hε p h0 hheight hstep hsum
  exact mem_image.mpr ⟨_, cover _ _ w hL, inv_inv _⟩

end LampSpeed
