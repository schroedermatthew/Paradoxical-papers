import RandomFinitePartitions.Reps
import RandomFinitePartitions.Scales

/-! # §§2.3 and 4. Theorem A and Proposition 4 reduced to single-scale sampling -/

open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
noncomputable section
namespace RandomFinitePartitions
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

def UAmenable (B : Geometry E) :=
  ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ p : Kernel E, ∀ x y, y ∈ B.W r x → p.defect x y < ε

def SequenceWitness (p : ℕ → Kernel E) :=
  ∀ x y, E.r x y → Tendsto (fun n => (p n).defect x y) atTop (𝓝 0)

def Amenable (E : Setoid X) := ∃ p : ℕ → Kernel E, SequenceWitness p

def FreeStages (E : Setoid X) :=
  ∃ (a : Source) (J : ℕ → Random E a.Ω), Vanishing a.μ J

def JoinedStages (E : Setoid X) :=
  ∃ (a : Source) (J : ℕ → Random E a.Ω), Increasing J ∧ Vanishing a.μ J

def phi (t : ℝ) := t / (1 + t/2)

theorem phi_le {t : ℝ} (h : 0 ≤ t) : phi t ≤ t :=
  div_le_self h (by linarith)

theorem Kernel.defect_nonneg (p : Kernel E) (x y : X) : 0 ≤ p.defect x y :=
  tsum_nonneg fun _ => abs_nonneg _

/-- The ordinary separation bound of Lemma 1. Joint Borel measurability
and finite cells are part of Random. This does not request a bit bound. -/
def Sampling (B : Geometry E) :=
  ∀ (p : Kernel E) (r : ℕ), 0 < r → ∀ η : ℝ, 0 < η →
    ∃ (a : Source) (J : Random E a.Ω), ∀ x y, y ∈ B.W r x →
      J.sep a.μ x y ≤ phi (p.defect x y) + η

theorem theoremA_12 {B : Geometry E} (sample : Sampling B) (h : UAmenable B) :
    PairEstimates B := by
  intro r hr ε he
  obtain ⟨p,hp⟩ := h r hr _ (half_pos he)
  obtain ⟨a,J,hJ⟩ := sample p r hr _ (half_pos he)
  refine ⟨a,J,?_⟩
  intro x y hy
  have b := phi_le (p.defect_nonneg x y)
  linarith [hp x y hy,hJ x y hy]

theorem theoremA_32 {B : Geometry E} (h : IncreasingBalls B) : PairEstimates B := by
  obtain ⟨a,J,_,bound⟩ := h
  intro r _ ε he
  obtain ⟨n,l,k⟩ := ((eventually_ge_atTop r).and (err_tendsto.eventually (gt_mem_nhds he))).exists
  refine ⟨a,J n,?_⟩
  intro x y hy
  have sub : (J n).cut x y ⊆ (J n).miss B (n+1) x :=
    fun _ h => ⟨y,B.mono (by omega) hy,h⟩
  exact (measureReal_mono sub).trans ((bound n x).trans k.le)

variable [StandardBorelSpace X]

/-- This implication uses the law of the least element, without sampling input. -/
theorem theoremA_21 {B : Geometry E} (h : PairEstimates B) : UAmenable B := by
  intro r hr ε he
  obtain ⟨a,J,e⟩ := h r hr (ε/3) (by positivity)
  obtain ⟨p,hp⟩ := law_kernel B.listed.some J a.μ
  exact ⟨p,fun x y hy => by linarith [hp x y,e x y hy]⟩

-- The printed reverse argument taken at every stage with one kernel per stage.
theorem alongTower {B : Geometry E} {a : Source} {J : ℕ → Random E a.Ω}
    (h : BallSequence B a.μ J) :
    ∃ p : ℕ → Kernel E, ∀ n x y, y ∈ B.W (n+1) x →
      (p n).defect x y ≤ 2 * err n := by
  choose p hp using fun n => law_kernel B.listed.some (J n) a.μ
  refine ⟨p,fun n x y hy => (hp n x y).trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono ?_).trans (h.2 n x)) (by norm_num))⟩
  exact fun _ cut => ⟨y,hy,cut⟩

theorem theoremA_31 {B : Geometry E} (h : IncreasingBalls B) : UAmenable B := by
  obtain ⟨a,J,h⟩ := h
  obtain ⟨p,e⟩ := alongTower (a := a) h
  intro r _ ε he
  obtain ⟨n,l,k⟩ := ((eventually_ge_atTop r).and
    (err_tendsto.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨p n,fun x y hy => ?_⟩
  exact lt_of_le_of_lt (e n x y (B.mono (Nat.le_succ_of_le l) hy)) (by linarith)

/-- Theorem A in the metric formulation, with the sampling step explicit. -/
theorem theoremA {B : Geometry E} (u : UniformBalls B) (s : Sampling B) :
    (UAmenable B ↔ PairEstimates B) ∧ (PairEstimates B ↔ IncreasingBalls B) :=
  ⟨⟨theoremA_12 s,fun h => theoremA_31 (theoremA_23 u h)⟩,⟨theoremA_23 u,theoremA_32⟩⟩

theorem proposition4_back (D : Listing E) (h : FreeStages E) : Amenable E := by
  obtain ⟨a,J,e⟩ := h
  choose p hp using fun n => law_kernel D (J n) a.μ
  refine ⟨p,?_⟩
  intro x y hxy
  have lim : Tendsto (fun n => 2 * (J n).sep a.μ x y) atTop (𝓝 0) := by
    simpa only [mul_zero] using (e x y hxy).const_mul (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => (p n).defect_nonneg x y) (fun n => hp n x y)

/-- Proposition 4. No monotonicity of the independent choices is needed. -/
theorem proposition4 (B : Geometry E) (s : Sampling B) :
    Amenable E ↔ FreeStages E := by
  refine ⟨?_,proposition4_back B.listed.some⟩
  rintro ⟨p,hp⟩
  choose a J hJ using fun n => s (p n) (n+1) (by omega) _ (err_pos n)
  let b := Source.stages a
  let f (n : ℕ) (w : b.Ω) : (a n).Ω := w n
  have hf (n) : MeasurePreserving (f n) b.μ (a n).μ :=
    measurePreserving_eval_infinitePi (fun i => (a i).μ) n
  refine ⟨b,fun n => (J n).pull (hf n).measurable,?_⟩
  intro x y hxy
  have lim : Tendsto (fun n => (p n).defect x y + err n) atTop (𝓝 0) := by
    simpa only [add_zero] using (hp x y hxy).add err_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [B.large _ _ hxy] with n h
  have a1 := (hf n).measureReal_preimage ((J n).cut_measurable x y).nullMeasurableSet
  exact a1.le.trans ((hJ n x y (B.mono (Nat.le_succ n) h)).trans
    (add_le_add_left (phi_le ((p n).defect_nonneg x y)) _))

end RandomFinitePartitions
