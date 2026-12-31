import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-! # Paper 7 §§12.2–12.3. Root weights and a full covered interior

Words store the newest bit at the front. A missing internal move fixes
the root and carries zero internal flow. The hypothesis on the rooted law
is invariance under following a specified internal color. Constructing the
random colored tree with this law is a separate step.
-/

open MeasureTheory Set Function Filter

namespace Paper7.Barrier
noncomputable section

/-- The probability weights of the two sorts of children contract uniformly. -/
theorem contraction {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (1:ℝ)/n + (n-1:ℝ)/(n+1) ∧ (1:ℝ)/n + (n-1:ℝ)/(n+1) < 1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : (0:ℝ) ≤ n-1 := by linarith
  constructor
  · positivity
  · field_simp
    linarith

/-- Sum the weights at distance d below a given word. -/
def levelMass (W : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0,w => W w
  | d+1,w => levelMass W d (false::w) + levelMass W d (true::w)

/-- The recursion W(wi) b(wi) = W(w) m_i gives a summable total over
all word lengths, uniformly over the allowed choices of b(w0). -/
theorem finite_mass {n : ℕ} (hn : 2 ≤ n)
    (W : List Bool → ℝ) (b : List Bool → ℕ)
    (hw : ∀ w, 0 ≤ W w) (root : W [] = 1) (hb : ∀ w, n ≤ b (false::w))
    (left : ∀ w, W (false::w) * b (false::w) = W w)
    (right : ∀ w, W (true::w) * ((n:ℝ)+1) = W w * ((n:ℝ)-1)) :
    Summable (fun d => levelMass W d []) := by
  let r := (1:ℝ)/n + (n-1:ℝ)/(n+1)
  obtain ⟨h₀,h₁⟩ := contraction hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have child (w) : W (false::w) + W (true::w) ≤ r * W w := by
    have hle := mul_le_mul_of_nonneg_left
      (show (n:ℝ) ≤ b (false::w) by exact_mod_cast hb w) (hw (false::w))
    rw [left] at hle
    unfold r
    rw [add_mul]
    apply add_le_add
    · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ np]
      exact hle
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),right,mul_comm]
  have estimate (d w) : 0 ≤ levelMass W d w ∧ levelMass W d w ≤ r^d * W w := by
    induction d generalizing w with
    | zero => simpa [levelMass] using hw w
    | succ d ih =>
      rw [levelMass]
      refine ⟨add_nonneg (ih _).1 (ih _).1, (add_le_add (ih _).2 (ih _).2).trans ?_⟩
      rw [← mul_add, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (child w) (pow_nonneg h₀ d)
  exact Summable.of_nonneg_of_le (fun d => (estimate d []).1)
    (fun d => by simpa only [root,mul_one] using (estimate d []).2)
    (summable_geometric_of_lt_one h₀ h₁)

section Root
variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {μ : Measure Ω}

/-- A symmetric rooted law, using the color involutions for internal edges.
The cost of each reserved departure is minus its signed outward flow. -/
structure InteriorLaw (C : Type) [Fintype C] (μ : Measure Ω) where
  turn : C → Ω → Ω
  stationary : ∀ c, MeasurePreserving (turn c) μ μ
  flow : C → Ω → ℝ
  integrable : ∀ c, Integrable (flow c) μ
  reverse : ∀ c x, flow c (turn c x) = -flow c x
  hole : Ω → ℝ
  cost : C → Ω → ℝ
  hole_nonneg : ∀ x, 0 ≤ hole x
  cost_nonneg : ∀ c x, 0 ≤ cost c x
  balance : ∀ x, ∑ c, flow c x = hole x + ∑ c, cost c x

namespace InteriorLaw
variable (L : InteriorLaw C μ)

/-- The internal contributions cancel in expectation, color by color. -/
theorem integral_zero (c : C) : (∫ x, L.flow c x ∂μ) = 0 := by
  have eq := integral_map (L.stationary c).measurable.aemeasurable
    (f := L.flow c) (by rw [(L.stationary c).map_eq]; exact (L.integrable c).aestronglyMeasurable)
  rw [(L.stationary c).map_eq] at eq
  simp only [L.reverse, integral_neg] at eq
  linarith

def Good (x : Ω) := L.hole x = 0 ∧ ∀ c, L.cost c x = 0

theorem good_ae : ∀ᵐ x ∂μ, L.Good x := by
  let f := fun x => ∑ c, L.flow c x
  have costs (x) : 0 ≤ ∑ c, L.cost c x := Finset.sum_nonneg fun c _ => L.cost_nonneg c x
  have hf : 0 ≤ f := by
    intro x
    exact (add_nonneg (L.hole_nonneg x) (costs x)).trans_eq (L.balance x).symm
  have hint : Integrable f μ := integrable_finsetSum _ fun c _ => L.integrable c
  have hi : (∫ x, f x ∂μ) = 0 := by
    unfold f
    rw [integral_finsetSum _ (fun c _ => L.integrable c)]
    simp [L.integral_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf hint).mp hi] with x hx
  have e : L.hole x + ∑ c, L.cost c x = 0 := (L.balance x).symm.trans hx
  have h := L.hole_nonneg x
  have hs := costs x
  refine ⟨by linarith, fun c => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => L.cost_nonneg i x)).mp
    (show (∑ i, L.cost i x) = 0 by linarith) c (Finset.mem_univ c)

theorem walk_preserving (w : List C) :
    MeasurePreserving (fun x => w.foldr L.turn x) μ μ := by
  induction w with
  | nil => exact MeasurePreserving.id μ
  | cons c w ih => exact (L.stationary c).comp ih

/-- One sample covers every interior vertex and has zero reserved flow at
every such vertex. All words are tested on this same sample. -/
theorem full [IsProbabilityMeasure μ] :
    ∃ x : Ω, ∀ w : List C, L.Good (w.foldr L.turn x) := by
  have all : ∀ᵐ x ∂μ, ∀ w : List C, L.Good (w.foldr L.turn x) := by
    exact ae_all_iff.mpr fun w => (L.walk_preserving w).quasiMeasurePreserving.ae L.good_ae
  exact all.exists

end InteriorLaw
end Root
end
end Paper7.Barrier
