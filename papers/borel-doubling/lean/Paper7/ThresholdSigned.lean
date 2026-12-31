import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Paper7.ThresholdTree

/-!
# Paper 7, §§6.5–7.2. Two signs of a generator

The game and blank bounds below have integer values. Denominators are kept
explicit when we test a patch so no rounding enters the strict comparison.
-/

namespace Paper7.Threshold

/-- Adjusted bounds for both tests of the two signs. -/
structure Pair where
  A : Bool → ℤ
  B : Bool → ℤ
  equal : A false + A true = B false + B true

/-- §6.5. The two blank values have nonpositive sum, so one can keep the
positive sign and raise the other to obtain an antisymmetric pair. -/
theorem blank_majorant (b : Bool → ℤ) (h : b true + b false ≤ 0) :
    ∃ u : Bool → ℤ, u true = b true ∧ u false = -u true ∧ ∀ g, b g ≤ u g := by
  refine ⟨fun g => if g then b true else -b true, rfl, rfl, ?_⟩
  intro g
  cases g <;> simp
  omega

/-- Equation (7). The two different time parameters each give a zero sum correction. -/
def adjust (β u : ℤ → Bool → ℤ) (hu : ∀ t, u t false = -u t true)
    (H q : ℤ) : Pair where
  A g := β q g - u q g
  B g := β q g - u (q + H) g
  equal := by rw [hu, hu (q+H)]; ring

def Pair.v (p : Pair) := max (p.A false) (p.A true)
def Pair.w (p : Pair) := min (p.B false) (p.B true)

/-- §7.1. The common pair sum puts the cheapest outgoing sign below the
largest incoming sign. -/
theorem Pair.w_le_v (p : Pair) : p.w ≤ p.v := by
  have := p.equal
  unfold w v
  omega

theorem Pair.realize (p : Pair) : (∃ g, p.A g = p.v) ∧ (∃ g, p.B g = p.w) := by
  constructor
  · rcases le_total (p.A false) (p.A true) with h | h
    · exact ⟨true, (max_eq_right h).symm⟩
    · exact ⟨false, (max_eq_left h).symm⟩
  · rcases le_total (p.B false) (p.B true) with h | h
    · exact ⟨false, (min_eq_left h).symm⟩
    · exact ⟨true, (min_eq_right h).symm⟩

/-- §7.4. Subtracting the other sign from the common pair sum gives the missing
bounds with the printed factor three. -/
theorem Pair.abs_bounds (p : Pair) {T : ℤ} (ha : p.v ≤ T) (hb : -T ≤ p.w) (g : Bool) :
    |p.A g| ≤ 3 * T ∧ |p.B g| ≤ 3 * T := by
  have := p.equal
  unfold v at ha
  unfold w at hb
  cases g <;> simp only [abs_le] <;> omega

/-- §7.2. Form the bound for a patch from its cost for older incidences and
its single departure at each higher level. Here D = 4n, so ε = 1/D. -/
theorem patch_budget {n k N D W S a other : ℤ}
    (hn : 0 ≤ n) (hN : 0 ≤ N) (hD : 1 ≤ D) (hk : 0 ≤ k) (hw : k ≤ W)
    (base : a ≤ k*N + other) (cost : D*other ≤ N*W + D*N*S*W) :
    a ≤ (n + 3 + 2*N + N*S) * W := by
  have hW : 0 ≤ W := hk.trans hw
  apply le_of_mul_le_mul_left _ (show 0 < D by omega)
  have h₁ := mul_le_mul_of_nonneg_left base (show 0 ≤ D by omega)
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ D*N by positivity)
  have h₃ := mul_nonneg (show 0 ≤ D-1 by omega) (mul_nonneg hN hW)
  have h₄ : 0 ≤ D*(n+3)*W := by positivity
  linarith only [h₁, h₂, h₃, h₄, cost]


/-- §7.2. One reserved departure and at most one cheap pair cannot prevent
the target from receiving a strictly excessive total. E is the reciprocal
of the allowance ε_j and r is the pair reserved for the departure. -/
theorem two_cheap_pairs {d : ℕ} {E T W : ℤ} (hd : 3 ≤ d) (hE : 0 < E) (hW : 0 < W)
    (hbig : E*T < (d:ℤ)-2) (v : Fin d → ℤ)
    (r : Fin d) (cap : ∀ I : Finset (Fin d), r ∉ I → (∑ i ∈ I, v i) ≤ T * W) :
    2 ≤ (Finset.univ.filter fun i => E * v i ≤ W).card := by
  let L := Finset.univ.filter fun i => E * v i ≤ W
  by_contra! bad
  change L.card < 2 at bad
  let U := (Finset.univ \ L) \ {r}
  have size : (d:ℤ)-2 ≤ U.card := by
    have hh := Finset.le_card_sdiff L (Finset.univ : Finset (Fin d))
    have hh' := Finset.le_card_sdiff {r} (Finset.univ \ L)
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    simp only [Finset.card_singleton] at hh'
    unfold U
    omega
  have hru : r ∉ U := by simp [U]
  have big : ∀ i ∈ U, W < E*v i := by
    intro i hi
    have nmem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    simpa [L] using nmem
  have hn : U.Nonempty := Finset.card_pos.mp (by omega)
  have count := Finset.sum_lt_sum_of_nonempty hn big
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at count
  have h := mul_le_mul_of_nonneg_left (cap U hru) hE.le
  have h' := mul_lt_mul_of_pos_right (hbig.trans_le size) hW
  linarith only [count, h, h']


/-- If each incoming pair can reserve a distinct departure, singleton tests
control all incoming signs. -/
theorem arrival_bound {d : ℕ} {T W : ℤ} (v : Fin d → ℤ)
    (cap : ∀ i, ∃ r : Fin d, i ≠ r ∧
      ∀ I : Finset (Fin d), r ∉ I → (∑ j ∈ I, v j) ≤ T * W) (i : Fin d) :
    v i ≤ T*W := by
  obtain ⟨r, h, hcap⟩ := cap i
  simpa using hcap {i} (by simp [Ne.symm h])

end Paper7.Threshold
