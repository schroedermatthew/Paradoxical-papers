import SubexponentialRanks.Balanced

/-! # §§6.2–6.3. The obstruction from the precise set inequality (12) -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical symmDiff
namespace SubexponentialRanks
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Inequality (12), left as an explicit hypothesis in the obstruction. -/
def Gap (μ : Measure X) (T : Bool → X → X) :=
  ∀ R : Set X, MeasurableSet R → (2-Real.sqrt 3) * μ.real R * (1-μ.real R) ≤
    max (μ.real ((T false ⁻¹' R) ∆ R)) (μ.real ((T true ⁻¹' R) ∆ R))

/-- The intermediate estimate obtained by applying (12) to the level set in (11). -/
theorem level_bound {p d : ℝ} (b : |p - 1/2| ≤ d/2)
    (g : (2-Real.sqrt 3) * p * (1-p) ≤ 2*d) :
    (2-Real.sqrt 3)*(1-d^2)/4 ≤ 2*d := by
  obtain ⟨l,r⟩ := abs_le.mp b
  have h : (1-d^2)/4 ≤ p*(1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
  have s : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr s),g]

theorem numeric {p d : ℝ} (b : |p - 1/2| ≤ d/2)
    (g : (2-Real.sqrt 3) * p * (1-p) ≤ 2*d) : 1/30 < d := by
  by_contra! small
  obtain ⟨l,r⟩ := abs_le.mp b
  have a : 29/60 ≤ p := by linarith
  have e : p ≤ 31/60 := by linarith
  have c : (899:ℝ)/3600 ≤ p * (1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr e)]
  have s : Real.sqrt 3 < 1733/1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have q := mul_le_mul_of_nonneg_left c (show 0 ≤ 2-Real.sqrt 3 by linarith)
  linarith

/-- Consequence of Lemma 8 for arbitrary measurable integer functions. -/
theorem lemma8_consequence {T : Bool → X → X} (h : ∀ b, MeasurePreserving (T b) μ μ)
    (gap : Gap μ T) {u : X → ℤ} (m : Measurable u) : 1/30 < delta μ T u := by
  obtain ⟨k,a,b⟩ := lemma7 T h m
  exact numeric a ((gap _ (measurable_level m k)).trans (max_le (b _) (b _)))

/-- Bounded convergence on the failure events, expressed via their decreasing tails. -/
theorem failure_small (μ : Measure X) [IsProbabilityMeasure μ] {T : X → X} (t : Measurable T)
    {u : ℕ → X → ℤ} (m : ∀ n, Measurable (u n))
    (h : ∀ x, ∀ᶠ n in atTop, u n x < u n (T x)) :
    ∀ᶠ n in atTop, μ.real (failure T (u n)) < 1/30 := by
  let A (n : ℕ) := ⋃ j ≥ n, failure T (u j)
  have b (n) : MeasurableSet (A n) := MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => measurableSet_le ((m j).comp t) (m j)
  have d : Antitone A := by
    intro i j l x hx
    obtain ⟨k,hk,e⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k,l.trans hk,e⟩
  have empty : ⋂ n, A n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp (h x)
    obtain ⟨j,l,jh⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
    exact (hn j l).not_ge jh
  filter_upwards [(fade (μ := μ) b d empty).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/30 by norm_num))] with n hn
  exact lt_of_le_of_lt (measureReal_mono (fun x hx => mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩)) hn

theorem path_gain {R : Y → Y → Prop} {u : ℕ → Y → ℤ} (r : Ranks R u)
    (z : ℕ → Y) (K : ℕ) (e : ∀ i, i < K → R (z i) (z (i+1))) :
    ∀ᶠ n in atTop, u n (z 0) + K ≤ u n (z K) := by
  induction K with
  | zero => exact Eventually.of_forall fun n => by simp
  | succ k ih =>
    filter_upwards [ih (fun i hi => e i (by omega)),r.2.2 _ _ (e k (by omega))] with n hn h
    omega

/-- Subdividing every edge into a finite positive number of steps preserves
the obstruction. The unrelated intermediate vertices need no measurable choice. -/
theorem no_ranks_subdivision {T : Bool → X → X} (h : ∀ b, MeasurePreserving (T b) μ μ)
    (gap : Gap μ T) {R : Y → Y → Prop} {a : X → Y} (ma : Measurable a)
    {K : ℕ} (pos : 0 < K)
    (paths : ∀ x b, ∃ z : ℕ → Y, z 0 = a x ∧ z K = a (T b x) ∧
      ∀ i, i < K → R (z i) (z (i+1))) : ¬ ∃ u, Ranks R u := by
  rintro ⟨u,r⟩
  let v (n) := u n ∘ a
  have mv (n) : Measurable (v n) := (r.1 n).comp ma
  have small (b) : ∀ᶠ n in atTop, μ.real (failure (T b) (v n)) < 1/30 := by
    apply failure_small μ (h b).measurable mv
    intro x
    obtain ⟨z,z0,zk,e⟩ := paths x b
    filter_upwards [path_gain r z K e] with n hn
    rw [z0,zk] at hn
    change u n (a x) < u n (a (T b x))
    omega
  obtain ⟨n,l,s⟩ := ((small false).and (small true)).exists
  exact (lemma8_consequence h gap (mv n)).not_ge (max_le l.le s.le)

end SubexponentialRanks
