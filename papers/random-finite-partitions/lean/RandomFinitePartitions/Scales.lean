import RandomFinitePartitions.Partition
import Mathlib.Probability.ProductMeasure

/-! # §2.3. Assemble the stages on one space and keep the exact tail constant -/

open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
noncomputable section
namespace RandomFinitePartitions

structure Source where
  Ω : Type
  [space : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]

attribute [instance] Source.space Source.standard Source.prob

def Source.stages (a : ℕ → Source) : Source where
  Ω := ∀ n, (a n).Ω
  μ := Measure.infinitePi (fun i => (a i).μ)

def Source.pair (a b : Source) : Source where
  Ω := a.Ω × b.Ω
  μ := a.μ.prod b.μ

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

def err (n : ℕ) : ℝ := (1/2 : ℝ)^(n+1)

theorem err_pos (n) : 0 < err n := by unfold err; positivity

theorem err_tendsto : Tendsto err atTop (𝓝 0) := by
  change Tendsto (fun n => err n) _ _
  simpa only [err,pow_succ,zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).mul_const (1/2 : ℝ)

theorem err_sum (n : ℕ) : HasSum (fun j => err (n+j+1)) (err n) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).mul_left (err n * (1/2))
  convert h using 1
  · ext j
    unfold err
    rw [show n+j+1+1 = n+1+1+j from by omega,pow_add,pow_succ _ (n+1)]
  · norm_num; ring

theorem union_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω}
    (F : ℕ → Set Ω) (sub : A ⊆ ⋃ i, F i) (n : ℕ)
    (e : ∀ j, μ.real (F j) ≤ err (n+j+1)) : μ.real A ≤ err n := by
  have h := err_sum n
  have a : μ A ≤ ENNReal.ofReal (err n) := by
    refine (measure_mono sub).trans ((measure_iUnion_le F).trans ?_)
    rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => (err_pos _).le) h.summable]
    apply tsum_le_tsum
    intro j
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (F j))).symm.le.trans (ENNReal.ofReal_le_ofReal (e j))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top a).trans
    (ENNReal.toReal_ofReal (err_pos n).le).le

def BallSequence (B : Geometry E) (μ : Measure Ω) (J : ℕ → Random E Ω) :=
  Increasing J ∧ ∀ n x, μ.real ((J n).miss B (n+1) x) ≤ err n

def PairEstimates (B : Geometry E) :=
  ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ (a : Source) (J : Random E a.Ω),
    ∀ x y, y ∈ B.W r x → J.sep a.μ x y ≤ ε

def IncreasingBalls (B : Geometry E) :=
  ∃ (a : Source) (J : ℕ → Random E a.Ω), BallSequence B a.μ J

def UniformBalls (B : Geometry E) :=
  ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ x, (B.W r x).ncard ≤ M


/-- Pointwise control on a whole ball, paying the ball cardinality once. -/
theorem one_scale {B : Geometry E} (u : UniformBalls B) (p : PairEstimates B) (n : ℕ) :
    ∃ (a : Source) (J : Random E a.Ω), ∀ x, a.μ.real (J.miss B (n+1) x) ≤ err (n+1) := by
  obtain ⟨M,m,hM⟩ := u (n+1)
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr m
  obtain ⟨a,J,hJ⟩ := p (n+1) (by omega) _ (div_pos (err_pos (n+1)) mp)
  refine ⟨a,J,fun x => (J.ball_bound a.μ B (n+1) x (hJ x)).trans ?_⟩
  have le : ((B.W (n+1) x).ncard : ℝ) ≤ M := by exact_mod_cast hM x
  exact (mul_le_mul_of_nonneg_right le (div_pos (err_pos (n+1)) mp).le).trans
    (mul_div_cancel₀ _ mp.ne').le

/-- Theorem A(2) implies (3), in the metric formulation of §2.1. -/
theorem theoremA_23 {B : Geometry E} (u : UniformBalls B) (p : PairEstimates B) :
    IncreasingBalls B := by
  choose a J hj using one_scale u p
  let b := Source.stages a
  let f (n : ℕ) (w : b.Ω) : (a n).Ω := w n
  have hf (n) : MeasurePreserving (f n) b.μ (a n).μ :=
    measurePreserving_eval_infinitePi (fun i => (a i).μ) n
  let K (n) := (J n).pull (hf n).measurable
  refine ⟨b,tail K,tail_increasing _,?_⟩
  intro n x
  apply union_bound b.μ (fun j => (K (n+j)).miss B (n+j+1) x) _ n
  · intro j
    have e := (hf (n+j)).measureReal_preimage
      ((J (n+j)).miss_measurable B (n+j+1) x).nullMeasurableSet
    exact e.le.trans (hj _ x)
  · rintro ω ⟨y,hy,h⟩
    change ¬ ∀ i, n ≤ i → ((K i).part ω).r x y at h
    push Not at h
    obtain ⟨i,l,h⟩ := h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    exact mem_iUnion.mpr ⟨j,y,B.mono (by omega) hy,h⟩

/-- The summable estimate holds simultaneously on each fixed component. -/
theorem covers_component {B : Geometry E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Random E Ω} (h : BallSequence B μ J) (D : Listing E) (x : X) :
    ∀ᵐ ω ∂μ, ∀ y, E.r x y → ∀ᶠ n in atTop, ω ∉ (J n).miss B (n+1) y := by
  have ev (y) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ (J n).miss B (n+1) y := by
    refine ae_eventually_notMem ?_
    have sm : Summable err := by
      apply (summable_nat_add_iff 1).mp
      simpa only [zero_add] using (err_sum 0).summable
    have b : (∑' j, μ ((J j).miss B (j+1) y)) ≤ ENNReal.ofReal (∑' j, err j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (err_pos _).le) sm]
      exact tsum_le_tsum (fun j => (ENNReal.ofReal_toReal
        (measure_ne_top μ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (h.2 j y)))
    exact ne_of_lt (b.trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [ae_all_iff.mpr (fun i => ev (D.atIndex x i))] with ω e y hy
  obtain ⟨i,rfl⟩ := D.locate hy
  exact e i

end RandomFinitePartitions
