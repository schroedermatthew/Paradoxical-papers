import PadicSeparation.Repeated
import PadicSeparation.Corollary

/-! §4.2–5. The uniform maximum and all metric conclusions from
the polynomial count and the discriminant input. -/
noncomputable section
open Filter Polynomial MeasureTheory Topology
open scoped ENNReal
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

def remainder (p : ℕ) (a τ : ℝ) (K : ℕ) :=
  overhead p τ K + (4*τ+1)*(a+1)

theorem charge_le {a τ : ℝ} {P : ℤ[X]} {N : ℕ} (K : ℕ) (ha : 0 ≤ a) (ht : 0 ≤ τ)
    (hn : 2 ≤ N) (ad : allowed N ⌊(N:ℝ)^a⌋₊ P) :
    charge p a τ K N P ≤ (τ+a+1)*scale p N + remainder p a τ K * N := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have np : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have nl := Real.logb_nonneg pp (show 1 ≤ (N:ℝ) by linarith)
  have b := Real.logb_nonneg pp (by norm_num : (1:ℝ) ≤ 2)
  have pos : 0 ≤ overhead p τ K := by unfold overhead; positivity
  have le : Real.logb p (M P) ≤ (a+1)*N := by
    have sq : Real.sqrt ((N:ℝ)+1) ≤ N := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    have t := Real.logb_le_logb_of_le pp (zero_lt_one.trans_le (M_ge ad.1))
      ((factor_bound ad (dvd_refl _)).2.trans
        (mul_le_mul_of_nonneg_right sq (by positivity)))
    rw [Real.logb_mul (by positivity) (by positivity)] at t
    have eq : Real.logb p ((N:ℝ)^a) = a * Real.logb p N := by
      rw [Real.logb,Real.log_rpow (by positivity),Real.logb,← mul_div_assoc]
    rw [eq] at t
    have u := mul_le_mul_of_nonneg_left (log_nat (p := p) N (by omega))
      (show 0 ≤ a+1 by positivity)
    linarith
  unfold charge
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ad.2.1) (by positivity))
    (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 4*τ+1))).trans ?_
  unfold remainder scale
  exact le_of_eq (by ring)

theorem maximum_le {x : ℤ_[p]} {a τ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ τ)
    {K N : ℕ} (hk : 2 ≤ K) (hn : K ≤ N) (u : ∀ T ≥ K, Individual a τ x T) :
    V a N x ≤ (⌊(τ+a+1)*scale p N + remainder p a τ K * N⌋₊ : ℕ∞) := by
  rw [V,maxVal_eq]
  apply iSup_le
  rintro ⟨P,ad⟩
  have sm := (factor_bound ad (dvd_refl _)).2
  obtain ⟨nz,le⟩ := charge_total ha ht hk hn u P ad.1 ad.2.1 sm
  rw [ν,ite_eq_right nz,ENat.natCast_le_natCast]
  exact Nat.le_floor (le.trans (charge_le K ha ht (hk.trans hn) ad))

theorem proposition5 {x : ℤ_[p]} {a τ : ℝ} (ha : 0 ≤ a) (ht : a+1 < τ)
    (d : Discriminants p a) (out : x ∉ exceptional p a τ) :
    L a x ≤ ENNReal.ofReal (τ+a+1) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and
    (eventually_individual ha ht d out))
  have hk := (hK K le_rfl).1
  have tp : 0 < τ := by linarith
  let R := remainder p a τ K
  have small : Tendsto (fun n : ℕ => R / Real.logb p n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Real.tendsto_logb_atTop pp).comp tendsto_natCast_atTop_atTop)
  have lim := ENNReal.tendsto_ofReal (small.const_add (τ+a+1))
  rw [add_zero] at lim
  refine le_trans (limsup_le_limsup (u := fun n => ratio a n x) ?_) lim.limsup_eq.le
  filter_upwards [eventually_ge_atTop K] with n hn
  have n1 : 1 < n := hk.trans hn
  have np : 1 < (n:ℝ) := by exact_mod_cast n1
  have ln := Real.logb_pos pp np
  have ls := scale_pos (p := p) n1
  have v := ENat.toENNReal_mono (maximum_le ha tp.le hk hn (fun t h => (hK t h).2) (x := x))
  have rp : 0 ≤ R := by
    have b := Real.logb_nonneg pp (by norm_num : (1:ℝ) ≤ 2)
    unfold R remainder overhead
    positivity
  let B := (τ+a+1)*scale p n + R*n
  have bp : 0 ≤ B := by unfold B; positivity
  have floor : (V a n x).toENNReal ≤ ENNReal.ofReal B := by
    refine v.trans ?_
    simpa using ENNReal.ofReal_le_ofReal (Nat.floor_le bp)
  have eq : τ+a+1 + R / Real.logb p n = B / scale p n := by
    unfold B scale
    field_simp
  rw [eq,ENNReal.ofReal_div_of_pos ls]
  exact ENNReal.div_le_div_right floor _

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

theorem estimates_of_inputs (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (count : ∀ a : ℝ, 0 ≤ a → ∃ C, 0 ≤ C ∧ FactorCount a C)
    (disc : ∀ a : ℝ, 0 ≤ a → Discriminants p a) :
    Estimates μ := by
  intro a ha τ ht
  obtain ⟨C,hc,h⟩ := count a ha
  exact ⟨exceptional p a τ,lemma4_null μ ht hc h,lemma4_dim ha ht hc h,
    fun _ => proposition5 ha ht (disc a ha)⟩

end PadicSeparation
