import Paper7.ThresholdSigned

/-!
# Paper 7, §§7.2–7.4. Simultaneous induction for the signed construction

The numerical hypotheses are target patch tests after charging the older
incidences, and singleton tests after charging the cheap departures. Neither
the monotonicity of the medians nor any individual bounds are assumed.
-/

noncomputable section

namespace Paper7.Threshold

/-- Level j+1 is indexed by j here. The entry of `upper` at time t is
evaluated at q = t − H_{j+1}. E is the reciprocal of ε_{j+1}. -/
structure Levels (n : ℕ) where
  d : ℕ → ℕ
  E : ℕ → ℤ
  T : ℕ → ℤ
  hd : ∀ j, 3 ≤ d j
  hE : ∀ j, 0 < E j
  hT : ∀ j, (n:ℤ) + 3 ≤ T j
  big : ∀ j, E j * T j < (d j : ℤ) - 2
  base : ℤ → Palette n → Pair
  upper : (j : ℕ) → ℤ → Fin (d j) → Pair

namespace Levels

variable {n k R : ℕ} (L : Levels n)

def V (t : ℤ) (i : Palette n) := (L.base t i).v
def M (t : ℤ) := median (L.V t)
def W (k : ℕ) (t : ℤ) := (k:ℤ) - L.M t

def Cheap (k : ℕ) (t : ℤ) : Prop :=
  ∀ j, 2 ≤ (Finset.univ.filter fun i => L.E j * (L.upper j t i).v ≤ L.W k (t-1)).card

/-- The induction assertions at one height. -/
structure Good (k : ℕ) (t : ℤ) : Prop where
  nonpos : L.M t ≤ 0
  mono : L.M t ≤ L.M (t-1)
  cheap : L.Cheap k t
  baseNow : ∀ i, (L.base t i).v ≤ ((n:ℤ)+3)*L.W k t
  baseOld : ∀ i g, |(L.base (t-1) i).A g| ≤ 3 * (((n:ℤ)+3)*L.W k t) ∧
    |(L.base (t-1) i).B g| ≤ 3 * (((n:ℤ)+3)*L.W k t)
  positive : ∀ j i g, |(L.upper j t i).A g| ≤ 3 * (L.T j * L.W k t) ∧
    |(L.upper j t i).B g| ≤ 3 * (L.T j * L.W k t)

/-- §7.2. One departure can be reserved avoiding any one pair, and any
collection of distinct other pairs can realize their incoming maxima. -/
def TargetTests (k : ℕ) (t : ℤ) : Prop :=
  ∀ j, ∀ i : Fin (L.d j), ∃ r : Fin (L.d j), i ≠ r ∧
    ∀ I : Finset (Fin (L.d j)), r ∉ I →
      (∑ c ∈ I, (L.upper j t c).v) ≤ L.T j * L.W k (t-1)

theorem cheap_of_tests (hk : 0 < k) {t : ℤ} (h : L.M (t-1) ≤ 0)
    (tests : L.TargetTests k t) : L.Cheap k t := by
  intro j
  have hd := L.hd j
  obtain ⟨r, _, cap⟩ := tests j ⟨0, by omega⟩
  exact two_cheap_pairs hd (L.hE j) (by unfold W; omega) (L.big j)
    (fun i => (L.upper j t i).v) r cap

/-- A singleton test specifying the number of remaining base arrivals and
departures, an optional reserved pair, and the signed contribution already fixed. -/
def Test (k R : ℕ) (t : ℤ) (a b : ℕ) (reserved : Finset (Palette n)) (z : ℤ) : Prop :=
  ∀ I O : Finset (Palette n), I.card = a → O.card = b → Disjoint I O →
    Disjoint reserved I → Disjoint reserved O →
      (4*(n:ℤ)) * ((∑ i ∈ I, L.V t i) - (∑ i ∈ O, (L.base (t-1) i).w) +
        z - cutoff k R t) ≤ L.W k (t-1)

/-- The four choices for a singleton in §§7.3–7.4. -/
structure SingleTests (k R : ℕ) (t : ℤ) : Prop where
  plain : L.Test k R t n (n+1) ∅ 0
  incoming : ∀ i, L.Test k R t (n-1) (n+1) {i} (L.base t i).v
  outgoing : ∀ i, L.Test k R t n n {i} (-(L.base (t-1) i).w)
  higher : ∀ j i, L.Test k R t n (n+1) ∅ (-(L.upper j t i).w)

/-- Median selection with prescribed contributions. -/
theorem test_bound {t z : ℤ} {a b : ℕ} {r : Finset (Palette n)}
    (h : L.Test k R t a b r z) (room : a+b+r.card ≤ 2*n+1) :
    4*(n:ℤ) * ((a:ℤ)*L.M t - (b:ℤ)*L.M (t-1) + z - cutoff k R t) ≤ L.W k (t-1) := by
  obtain ⟨I,O,hi,ho,hd,hri,hro,hl,hu⟩ := median_totals (L.V t) (L.V (t-1))
    (fun i => (L.base (t-1) i).w) (fun i => (L.base (t-1) i).w_le_v) r room
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left_or_right hl hu z (cutoff k R t)) (by positivity))
    (h I O hi ho hd hri hro)
  where
    sub_le_sub_left_or_right {s u x y : ℤ} (hs : s ≤ u) (hx : x ≤ y) (a b : ℤ) :
        s-y+a-b ≤ u-x+a-b := by omega

/-- §7.3. Multiply (9) by 4n. Integrality lets us delete the fractional
error, so that the drop is strict as soon as the cutoff is negative. -/
theorem slope (hk : k < n) {t : ℤ} (prev : L.M (t-1) ≤ 0)
    (tests : L.SingleTests k R t) :
    (n:ℤ) * (L.M t - L.M (t-1)) ≤ cutoff k R t := by
  have h := L.test_bound tests.plain (by simp; omega)
  push_cast at h
  unfold W at h
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_left
    (show 1 ≤ (n:ℤ) * (L.M t - L.M (t-1)) - cutoff k R t by omega)
    (show 0 ≤ 4*(n:ℤ) by omega)
  have upper := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*(n:ℤ)-1 by omega) prev
  linarith only [h, lower, upper, show (k:ℤ) < 4*n by omega]

theorem no_rise (hk : k < n) {t : ℤ} (prev : L.M (t-1) ≤ 0)
    (tests : L.SingleTests k R t) : L.M t ≤ L.M (t-1) := by
  have h := (L.slope hk prev tests).trans (cutoff_le k R t)
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_left
    (show 1 ≤ L.M t - L.M (t-1) by omega) (Int.natCast_nonneg n)
  rw [mul_one] at lower
  omega

/-- §7.4. All three tests with one specified sign have the same estimate.
We bound the other base departures by zero and the positive departures by W_t. -/
theorem individual {t z : ℤ} {a b : ℕ} {r : Finset (Palette n)}
    (hn : 0 < n) (prev : L.M (t-1) ≤ 0) (mono : L.M t ≤ L.M (t-1))
    (h : L.Test k R t a b r z) (room : a+b+r.card ≤ 2*n+1) (ha : a ≤ n) :
    z ≤ ((n:ℤ)+3) * L.W k t := by
  have hW : (k:ℤ) ≤ L.W k t := by unfold W; omega
  have h₀ : 0 ≤ L.W k t := by omega
  have scaled := L.test_bound h room
  have budget : L.W k (t-1) ≤ 4*(n:ℤ)*L.W k t := by
    have h₁ : L.W k (t-1) ≤ L.W k t := by unfold W; omega
    exact h₁.trans (le_mul_of_one_le_left h₀ (by omega))
  have cost := le_of_mul_le_mul_left (scaled.trans budget) (by omega)
  have out := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b) prev
  have inc := mul_le_mul (show (a:ℤ) ≤ n by omega)
    (show -L.M t ≤ L.W k t by unfold W; omega) (by omega) (Int.natCast_nonneg n)
  linarith only [cost, out, inc, hW, h₀, cutoff_le k R t]

/-- Step of the simultaneous induction. The patch tests come first, and the
singleton tests need only the resulting cheap-pair assertion at this height. -/
theorem good_step (hk : k < n) (hk' : 0 < k) {t : ℤ} (old : L.Good k (t-1))
    (targets : L.TargetTests k t) (single : L.Cheap k t → L.SingleTests k R t) :
    L.Good k t := by
  have cheap := L.cheap_of_tests hk' old.nonpos targets
  have tests := single cheap
  have mono := L.no_rise hk old.nonpos tests
  have now := mono.trans old.nonpos
  have hW : 0 ≤ L.W k t := by unfold W; omega
  have grow : L.W k (t-1) ≤ L.W k t := by unfold W; omega
  have hn : 0 < n := by omega
  refine ⟨now, mono, cheap, ?_, ?_, ?_⟩
  · intro i
    exact L.individual hn old.nonpos mono (tests.incoming i) (by simp; omega) (by omega)
  · intro i g
    have ha := (old.baseNow i).trans
      (mul_le_mul_of_nonneg_left grow (show (0:ℤ) ≤ n+3 by omega))
    have hb := L.individual hn old.nonpos mono (tests.outgoing i) (by simp; omega) le_rfl
    exact Pair.abs_bounds _ ha (by omega) g
  · intro j i g
    have hT := L.hT j
    have ha := (arrival_bound (fun c => (L.upper j t c).v) (targets j) i).trans
      (mul_le_mul_of_nonneg_left grow (by omega))
    have hb := (L.individual hn old.nonpos mono (tests.higher j i) (by simp; omega)
      le_rfl).trans (mul_le_mul_of_nonneg_right hT hW)
    exact Pair.abs_bounds _ ha (by omega) g

/-- The two extrema suffice for recording the vanishing games below −R. -/
def ZeroAt (t : ℤ) : Prop :=
  (∀ i, (L.base t i).v = 0 ∧ (L.base t i).w = 0) ∧
  (∀ j i, (L.upper j t i).v = 0 ∧ (L.upper j t i).w = 0)

theorem median_zero {t : ℤ} (h : L.ZeroAt t) : L.M t = 0 := by
  have he : L.V t = fun _ => 0 := funext fun i => (h.1 i).1
  rw [M, he, median_const]

theorem good_low {t : ℤ} (k : ℕ) (h : L.ZeroAt t) (prev : L.ZeroAt (t-1)) :
    L.Good k t := by
  have hm := L.median_zero h
  have hp := L.median_zero prev
  have hw : 0 ≤ L.W k t := by unfold W; omega
  have hb : 0 ≤ ((n:ℤ)+3) * L.W k t := by positivity
  refine ⟨hm.le, by omega, ?_, ?_, ?_, ?_⟩
  · intro j
    have hd := L.hd j
    have wn : 0 ≤ L.W k (t-1) := by unfold W; omega
    have all : ∀ i, L.E j * (L.upper j t i).v ≤ L.W k (t-1) := by
      intro i
      rw [(h.2 j i).1, mul_zero]
      exact wn
    rw [Finset.filter_true_of_mem (fun i _ => all i), Finset.card_univ, Fintype.card_fin]
    omega
  · intro i
    rw [(h.1 i).1]
    exact hb
  · intro i g
    obtain ⟨hv, hu⟩ := prev.1 i
    exact Pair.abs_bounds _ (by omega) (by omega) g
  · intro j i g
    obtain ⟨hv, hu⟩ := h.2 j i
    have hT := L.hT j
    have ht := mul_nonneg (show 0 ≤ L.T j by omega) hw
    exact Pair.abs_bounds _ (by omega) (by omega) g

/-- §§7.1–7.4. A conditional exclusion from the two numerical families of
patch tests. Target tests at t may use the full induction assertions at any
earlier time. No hypothesis on earlier times is needed for singleton tests except the sign of the preceding budget. -/
theorem minimal_obstruction (hk : k < n) (hk' : 0 < k)
    (low : ∀ t < -(R:ℤ), L.ZeroAt t)
    (high : ∀ i, L.V ((R:ℤ)+1) i = L.V R i)
    (targets : ∀ t, -(R:ℤ) ≤ t → (∀ s < t, L.Good k s) → L.TargetTests k t)
    (single : ∀ t, -(R:ℤ) ≤ t → 0 ≤ L.W k (t-1) → L.Cheap k t → L.SingleTests k R t) : False := by
  have good : ∀ t, L.Good k t := by
    refine by_height (P := L.Good k) (-(R:ℤ)) ?_ ?_
    · intro t ht
      exact L.good_low k (low t ht) (low (t-1) (by omega))
    · intro t ht ih
      have prev := ih (t-1) (by omega)
      have bound : 0 ≤ L.W k (t-1) := by unfold W; have := prev.nonpos; omega
      exact L.good_step hk hk' prev (targets t ht ih) (single t ht bound)
  have bound : 0 ≤ L.W k ((R:ℤ)+1-1) := by
    rw [add_sub_cancel_right, W]
    have := (good R).nonpos
    omega
  have tests := single ((R:ℤ)+1) (by omega) bound (good _).cheap
  have step := L.slope hk (good _).nonpos tests
  have he : L.M ((R:ℤ)+1) = L.M R := congrArg median (funext high)
  rw [he, add_sub_cancel_right, cutoff, ite_eq_right (by omega)] at step
  simp at step

end Levels
end Paper7.Threshold
