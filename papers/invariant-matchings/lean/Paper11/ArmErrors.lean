import Paper11.SpreadHeights
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Paper 11: the error of a potential on the arms (Section 11.3)

The left side of (10) for a potential that is constant on every slice. For a fixed potential the bound on the error is an open condition on the arms. For the potential made from the
heights of the slices the errors of the arms are estimated on the prescribed pairs.
-/

namespace Paper11

open Set Function Topology MeasureTheory Paper3 PartialForests BlockTreeSpec Charges Word
open scoped ENNReal

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-- The prescribed difference on the arm `j`: it is `c_j` times the indicator function of `L ∩ R` for the centers on side `0`, and `0` for the centers on side `1`. -/
noncomputable def wanted (R : Set X.V) (e : Bool) (j : Fin p.d) (v : X.V) : ℝ := if e then 0 else (coef n j : ℝ) * (X.LV ∩ R).indicator 1 v

/-- The potential is constant on every slice of the product part. -/
def SliceConst (P : X.V → ℝ) : Prop := ∃ H : Cube → ℝ, ∀ y, P (X.up y) = H y.2

/-- **The error of a potential**: the left side of (10). -/
noncomputable def err (θ : X.Choices) (R : Set X.V) (P : X.V → ℝ) : ℝ≥0∞ :=
  ∑ e, ∑ j, ∫⁻ v in range (X.ce e), ENNReal.ofReal |P ((X.sys θ).t (armName e j) v) - P v - X.wanted R e j v| ∂X.vol

/-! ### The approximations form an open set -/

/-- A potential along a map is a locally constant function of the map. -/
theorem comp_lc {W : Type*} [TopologicalSpace W] [CompactSpace W] {P : W → ℝ} (hP : IsLocallyConstant P) : IsLocallyConstant fun σ : C(W, W) => P ∘ σ := by
  obtain ⟨k, S, b, hS, -, -, hu, hb, -⟩ := hP.exists_levels
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ₀
  have h1 : ∀ i, ∀ᶠ σ : C(W, W) in nhds σ₀, σ ⁻¹' S i = σ₀ ⁻¹' S i := fun i => (IsLocallyConstant.iff_eventually_eq _).1 (locallyConstant_preimage (hS i)) σ₀
  filter_upwards [Filter.eventually_all.2 h1] with σ hσ
  funext v
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hu ▸ mem_univ (σ₀ v) : σ₀ v ∈ ⋃ i, S i)
  have h2 : v ∈ σ ⁻¹' S i := by rw [hσ i]; exact hi
  change P (σ v) = P (σ₀ v)
  rw [hb i _ hi, hb i _ h2]

theorem isOpen_err (R : Set X.V) {P : X.V → ℝ} (hP : IsLocallyConstant P) (ε : ℝ≥0∞) : IsOpen {θ : X.Choices | X.err θ R P < ε} := by
  rw [isOpen_iff_mem_nhds]
  intro θ₀ h0
  have h1 : ∀ v : Later p, ∀ᶠ θ : X.Choices in nhds θ₀, P ∘ (θ v).1 = P ∘ (θ₀ v).1 := fun v =>
    ((continuous_subtypeVal.comp (continuous_apply v)).tendsto θ₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1 (comp_lc hP) (θ₀ v).1)
  filter_upwards [Filter.eventually_all.2 h1] with θ hθ
  have h2 : X.err θ R P = X.err θ₀ R P := by
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    have h3 : ∀ v, P ((X.sys θ).t (armName e j) v) = P ((X.sys θ₀).t (armName e j) v) := fun v => by
      by_cases h : j = 0
      · subst h; rw [armName_zero]; rfl
      · rw [show armName e j = .inr (e, ⟨j, h⟩) from dite_eq_right h]
        exact congrFun (hθ (e, ⟨j, h⟩)) v
    simp only [h3]
  change X.err θ R P < ε
  rw [h2]; exact h0

/-! ### The approximations are dense -/

/-- The potential: the heights of the slices, decreased by `c_1` on the set `W` of centers. -/
noncomputable def pot (H : Cube → ℝ) (W : Set X.V) (v : X.V) : ℝ := H (X.newC v) - (coef n (0 : Fin p.d) : ℝ) * W.indicator 1 v

theorem pot_lc {H : Cube → ℝ} (hH : IsLocallyConstant H) {W : Set X.V} (hW : IsClopen W) : IsLocallyConstant (X.pot H W) := by
  classical
  have h1 : IsLocallyConstant (W.indicator (1 : X.V → ℝ)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    by_cases h : v ∈ W
    · filter_upwards [hW.2.mem_nhds h] with v' h'; rw [indicator_of_mem h, indicator_of_mem h']; rfl
    · filter_upwards [hW.1.isOpen_compl.mem_nhds h] with v' h'; rw [indicator_of_notMem h, indicator_of_notMem h']
  exact (hH.comp_continuous X.continuous_newC).sub (h1.comp fun r => (coef n (0 : Fin p.d) : ℝ) * r)

theorem abs_coef_le (j : Fin p.d) (hn : n ≤ p.d) : |(coef n j : ℝ)| ≤ p.d := by
  have h1 : (coef n j : ℝ) = if j.1 < n then (p.d : ℝ) - n else -(n : ℝ) := by rw [coef]; split_ifs <;> push_cast <;> rfl
  have h2 : (n : ℝ) ≤ p.d := by exact_mod_cast hn
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [h1]
  split_ifs
  · rw [abs_of_nonneg (sub_nonneg.2 h2)]; linarith
  · rw [abs_neg, abs_of_nonneg h3]; exact h2

section Estimates

variable {R W : Set X.V} (hLW : X.LV ∩ R ⊆ W) (hWs : W ⊆ range (X.ce false))
include hLW hWs

/-- The error at a point of a prescribed pair. -/
theorem abs_err_le {H : Cube → ℝ} (e : Bool) (j : Fin p.d) {U : Set X.V} (hUs : U ⊆ range (X.ce e)) (hUW : U ⊆ W ∨ Disjoint U W) {t : ℝ} (ht : U ⊆ W → t = gap n e j)
    (ht' : Disjoint U W → t = 0) {y y' : X.V} (hy : y ∈ U) (hy' : y' ∉ W) :
    ENNReal.ofReal |X.pot H W y' - X.pot H W y - X.wanted R e j y| ≤
      ENNReal.ofReal |(H (X.newC y') + 0) - (H (X.newC y) + t)| + (W \ (X.LV ∩ R)).indicator (fun _ => ENNReal.ofReal p.d) y := by
  have h1 : X.pot H W y' = H (X.newC y') := by rw [pot, indicator_of_notMem hy', mul_zero, sub_zero]
  rcases hUW with h | h
  · -- the source lies in `W`
    have hyW := h hy
    have he : e = false := by
      obtain ⟨c, hc⟩ := hUs hy
      obtain ⟨c', hc'⟩ := hWs hyW
      exact Option.some.inj (congrArg Sigma.fst (hc.trans hc'.symm))
    subst he
    have h2 : X.pot H W y = H (X.newC y) - coef n (0 : Fin p.d) := by rw [pot, indicator_of_mem hyW, Pi.one_apply, mul_one]
    have h3 : t = (coef n j : ℝ) - coef n (0 : Fin p.d) := ht h
    have h4 : X.wanted R false j y = (coef n j : ℝ) * (X.LV ∩ R).indicator 1 y := rfl
    rw [h1, h2, h3, h4]
    by_cases hyL : y ∈ X.LV ∩ R
    · rw [indicator_of_mem hyL, indicator_of_notMem fun h5 : y ∈ W \ (X.LV ∩ R) => h5.2 hyL, add_zero, Pi.one_apply]
      refine ENNReal.ofReal_le_ofReal (le_of_eq (congrArg _ ?_)); ring
    · rw [indicator_of_notMem hyL, indicator_of_mem (show y ∈ W \ (X.LV ∩ R) from ⟨hyW, hyL⟩), ← ENNReal.ofReal_add (abs_nonneg _) (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ = |((H (X.newC y') + 0) - (H (X.newC y) + ((coef n j : ℝ) - coef n (0 : Fin p.d)))) + coef n j| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_coef_le j X.n_lt.le))
  · have hyW : y ∉ W := disjoint_left.1 h hy
    have h2 : X.pot H W y = H (X.newC y) := by rw [pot, indicator_of_notMem hyW, mul_zero, sub_zero]
    have h4 : X.wanted R e j y = 0 := by
      cases e
      · change (coef n j : ℝ) * (X.LV ∩ R).indicator 1 y = 0
        rw [indicator_of_notMem fun h5 => hyW (hLW h5), mul_zero]
      · rfl
    rw [h1, h2, ht' h, h4, sub_zero, add_zero, add_zero]
    exact le_self_add

/-- The error of the fixed arms. -/
theorem err_first {H : Cube → ℝ} (e : Bool) (θ : X.Choices) (hR : IsClosed R) (hW : IsClopen W) :
    ∫⁻ v in range (X.ce e), ENNReal.ofReal |X.pot H W ((X.sys θ).t (armName e 0) v) - X.pot H W v - X.wanted R e 0 v| ∂X.vol ≤ ENNReal.ofReal p.d * X.vol (W \ (X.LV ∩ R)) := by
  have hm : MeasurableSet (W \ (X.LV ∩ R)) := hW.1.measurableSet.diff (X.isClosed_LV.inter hR).measurableSet
  have h1 : ∀ v ∈ range (X.ce e), ENNReal.ofReal |X.pot H W ((X.sys θ).t (armName e 0) v) - X.pot H W v - X.wanted R e 0 v| ≤
      (W \ (X.LV ∩ R)).indicator (fun _ => ENNReal.ofReal p.d) v := by
    rintro _ ⟨c, rfl⟩
    rw [armName_zero, show (X.sys θ).t (.inl (.inr e)) (X.ce e c) = X.first e c from X.base_first e c]
    have hy' : X.first e c ∉ W := fun h => by obtain ⟨c', hc'⟩ := hWs h; exact X.ce_ne_up false c' _ hc'
    have hg : gap n e (0 : Fin p.d) = 0 := by cases e; exacts [sub_self _, rfl]
    have hs : ({X.ce e c} : Set X.V) ⊆ W ∨ Disjoint {X.ce e c} W := by
      by_cases h : X.ce e c ∈ W
      · exact Or.inl (singleton_subset_iff.2 h)
      · exact Or.inr (disjoint_singleton_left.2 h)
    refine (X.abs_err_le (H := H) hLW hWs e 0 (U := {X.ce e c}) (by rintro _ rfl; exact ⟨c, rfl⟩) hs (t := 0) (fun _ => hg.symm) (fun _ => rfl) rfl hy').trans ?_
    have h2 : X.newC (X.first e c) = X.newC (X.ce e c) := rfl
    rw [h2, add_zero, sub_self, abs_zero, ENNReal.ofReal_zero, zero_add]
  calc _ ≤ ∫⁻ v in range (X.ce e), (W \ (X.LV ∩ R)).indicator (fun _ => ENNReal.ofReal p.d) v ∂X.vol :=
        setLIntegral_mono' (X.emb_ce e).isClopen_range.1.measurableSet h1
    _ ≤ ∫⁻ v, (W \ (X.LV ∩ R)).indicator (fun _ => ENNReal.ofReal p.d) v ∂X.vol := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_indicator_const hm _

/-- The error of an arm that is given by matched pairs. -/
theorem err_later {H : Cube → ℝ} (hH : IsLocallyConstant H) (v : Later p) {σ : X.V → X.V} (hσc : Continuous σ) {k : ℕ} {P : Fin k → Set X.V} (hP : ∀ i, IsClopen (P i))
    (hPd : Pairwise (Disjoint on P)) (hPU : ⋃ i, P i = X.src v) (hPW : ∀ i, P i ⊆ W ∨ Disjoint (P i) W) {t : Fin k → ℝ} (ht : ∀ i, P i ⊆ W → t i = gap n v.1 v.2.1)
    (ht' : ∀ i, Disjoint (P i) W → t i = 0) (hσ : ∀ y ∈ X.src v, σ y ∈ X.tgt v) {ε₀ : ℝ}
    (h : ∀ i, ∫⁻ y in P i, ENNReal.ofReal |(H (X.newC (σ y)) + 0) - (H (X.newC y) + t i)| ∂X.vol ≤
      ENNReal.ofReal p.d * X.vol (P i ∩ (W \ (X.LV ∩ R))) + X.vol (P i) * ENNReal.ofReal (2 * ε₀)) (hR : IsClosed R) (hW : IsClopen W) :
    ∫⁻ y in X.src v, ENNReal.ofReal |X.pot H W (σ y) - X.pot H W y - X.wanted R v.1 v.2.1 y| ∂X.vol ≤
      2 * ENNReal.ofReal p.d * X.vol (W \ (X.LV ∩ R)) + X.vol univ * ENNReal.ofReal (2 * ε₀) := by
  have hm : MeasurableSet (W \ (X.LV ∩ R)) := hW.1.measurableSet.diff (X.isClosed_LV.inter hR).measurableSet
  have hPs : ∀ i, P i ⊆ X.src v := fun i => hPU ▸ subset_iUnion P i
  have h1 : ∀ i, ∫⁻ y in P i, ENNReal.ofReal |X.pot H W (σ y) - X.pot H W y - X.wanted R v.1 v.2.1 y| ∂X.vol ≤
      2 * ENNReal.ofReal p.d * X.vol (P i ∩ (W \ (X.LV ∩ R))) + X.vol (P i) * ENNReal.ofReal (2 * ε₀) := fun i => by
    have hmeas : Measurable fun y => ENNReal.ofReal |(H (X.newC (σ y)) + 0) - (H (X.newC y) + t i)| := by
      have h2 : Continuous fun y => (H (X.newC (σ y)) + 0) - (H (X.newC y) + t i) :=
        ((hH.continuous.comp (X.continuous_newC.comp hσc)).add_const 0).sub ((hH.continuous.comp X.continuous_newC).add_const (t i))
      exact (ENNReal.measurable_ofReal.comp h2.abs.measurable)
    calc _ ≤ ∫⁻ y in P i, (ENNReal.ofReal |(H (X.newC (σ y)) + 0) - (H (X.newC y) + t i)| + (W \ (X.LV ∩ R)).indicator (fun _ => ENNReal.ofReal p.d) y) ∂X.vol :=
          setLIntegral_mono' (hP i).1.measurableSet fun y hy => X.abs_err_le hLW hWs v.1 v.2.1 (hPs i) (hPW i) (ht i) (ht' i) hy fun h2 => by
            obtain ⟨c, hc⟩ := hWs h2
            obtain ⟨x, -, hx⟩ := hσ y (hPs i hy)
            exact X.ce_ne_up false c _ (hc.trans hx.symm)
      _ = ∫⁻ y in P i, ENNReal.ofReal |(H (X.newC (σ y)) + 0) - (H (X.newC y) + t i)| ∂X.vol + ENNReal.ofReal p.d * X.vol (P i ∩ (W \ (X.LV ∩ R))) := by
          rw [lintegral_add_left hmeas, lintegral_indicator_const hm, Measure.restrict_apply hm, inter_comm]
      _ ≤ (ENNReal.ofReal p.d * X.vol (P i ∩ (W \ (X.LV ∩ R))) + X.vol (P i) * ENNReal.ofReal (2 * ε₀)) + ENNReal.ofReal p.d * X.vol (P i ∩ (W \ (X.LV ∩ R))) := by
          gcongr; exact h i
      _ = _ := by ring
  rw [← hPU, lintegral_iUnion (fun i => (hP i).1.measurableSet) hPd, tsum_fintype]
  calc _ ≤ ∑ i, (2 * ENNReal.ofReal p.d * X.vol (P i ∩ (W \ (X.LV ∩ R))) + X.vol (P i) * ENNReal.ofReal (2 * ε₀)) := Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * ENNReal.ofReal p.d * X.vol (⋃ i, P i ∩ (W \ (X.LV ∩ R))) + X.vol (⋃ i, P i) * ENNReal.ofReal (2 * ε₀) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, measure_iUnion hPd fun i => (hP i).1.measurableSet, tsum_fintype,
          measure_iUnion (fun i j hij => (hPd hij).mono inter_subset_left inter_subset_left) fun i => (hP i).1.measurableSet.inter hm, tsum_fintype]
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · gcongr; exact iUnion_subset fun i => inter_subset_right
        · gcongr; exact subset_univ _

end Estimates

end Star

end Paper11
