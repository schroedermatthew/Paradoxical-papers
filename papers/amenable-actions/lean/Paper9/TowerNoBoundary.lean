import Paper9.TowerRepeat
import Paper9.TowerWeak

/-! §7.2, Lemma 19 without (B). The local clopen discrepancy
argument and weak limit of class probabilities apply to all
continuous real functions of mean zero. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns
variable {d : Columns G X} {N H k : ℕ} {δ η : ℝ}

variable [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]
    [Nonempty X]

variable [MeasurableSpace X] [BorelSpace X] [Countable G] {v : Test G X}

omit [ContinuousConstSMul G X] [Nonempty X] [Countable G] in
lemma score_mass (d : Columns G X) {μ : Measure X} [IsProbabilityMeasure μ]
    (hi : Invariant d.T μ) (a : IsClopen A) (b : IsClopen B)
    (h : ∀ x, (d.score A B x : ℝ) ≤ δ * d.height x) :
    μ.real A - μ.real B ≤ δ := by
  have p := real_counts d.t.tower hi a b isClopen_univ 1 (-1) (-δ) (fun x => by
    have u := h x
    simp only [score,height,qty,Int.cast_sub,Int.cast_natCast,inter_univ] at *
    linarith only [u])
  rw [probReal_univ] at p
  linarith only [p]

variable [PerfectSpace X]

theorem smooth_without_boundary (hm : MulAction.IsMinimal G X) (cmp : Strict G X) :
    Smoothing G X := by
  intro R hr g U a ε p _
  let V := (fun z => g • z) ⁻¹' U
  let v : Test G X := ⟨V,U,a.preimage (continuous_const_smul g),a,
    fun μ _ _ => congrArg ENNReal.toReal (measure_preimage_smul μ g U)⟩
  obtain ⟨b⟩ := base_map hr
  let d : Columns G X := ⟨R,hr,b⟩
  obtain ⟨N,bound⟩ := class_bound hr.tower
  obtain ⟨L,lp⟩ := exists_nat_gt (N / ε)
  obtain ⟨w,le,h⟩ := dilute hm cmp v d (N := N) (fun x => (bound x).2) L
  refine ⟨w.T,w.t,le,?_⟩
  have lim (x : X) : |(w.score V U x : ℝ)| ≤ ε * w.height x := by
    by_cases eq : w.score V U x = 0
    · rw [eq,Int.cast_zero,abs_zero]
      positivity
    have l : L ≤ w.height x := (h x).2 eq
    have k : |(w.score V U x : ℝ)| ≤ (N : ℝ) := by
      rw [abs_le]
      exact_mod_cast (h x).1
    rw [mul_comm]
    exact k.trans (((div_lt_iff₀ p).mp lp).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) p.le))
  intro μ prob hi
  refine abs_le.mpr ⟨?_,score_mass w hi v.a v.b (fun x => (abs_le.mp (lim x)).2)⟩
  have k (x) : (w.score U V x : ℝ) ≤ ε * w.height x := by
    have r := (abs_le.mp (lim x)).1
    simp only [score,Int.cast_sub] at *
    linarith only [r]
  linarith only [score_mass w hi v.b v.a k]

end Columns

/-- Lemma 19, with a strict error bound and no finite-value
restriction. Fixed-point boundaries play no role. -/
theorem lemma19_general [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]
    [Nonempty X] [PerfectSpace X] [MeasurableSpace X] [BorelSpace X] [Countable G]
    {R : X → X → Prop} (am : Amenable G) (hm : MulAction.IsMinimal G X) (hr : GTower G R)
    (f : C(X,ℝ)) (zero : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      (∫ y, f y ∂μ) = 0) {ε : ℝ} (p : 0 < ε) :
    ∃ T : X → X → Prop, ∃ t : GTower G T, R ≤ T ∧
      ∀ x, |(∑ y ∈ (fin t.tower x).toFinset, f y) / (fiber T x).ncard| < ε :=
  average_of_smoothing hr (Columns.smooth_without_boundary hm (strict_comparison am)) f zero p

end Paper9.Tower
