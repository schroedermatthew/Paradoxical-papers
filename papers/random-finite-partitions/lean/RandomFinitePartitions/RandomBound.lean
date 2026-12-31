import RandomFinitePartitions.Waiting

/-! # §4.1. A single random bound suffices after parameterized sampling -/

open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
noncomputable section
namespace RandomFinitePartitions
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- Lemma 1's joint estimate with a standard Borel parameter. Only the
separation estimate is requested here. -/
def ParametricSampling (B : Geometry E) :=
  ∀ (a : Source) (p : a.Ω → Kernel E),
    Measurable (fun z : a.Ω × X × X => (p z.1).p z.2.1 z.2.2) →
      ∀ r : ℕ, 0 < r → ∀ η : ℝ, 0 < η →
        ∃ (b : Source) (J : Random E (a.Ω × b.Ω)), ∀ ω x y, y ∈ B.W r x →
          b.μ.real {t | (ω,t) ∈ J.cut x y} ≤ phi ((p ω).defect x y) + η

theorem ParametricSampling.single {B : Geometry E} (s : ParametricSampling B) : Sampling B := by
  intro p r hr η e
  let a : Source := { Ω := Unit, μ := Measure.dirac () }
  obtain ⟨b,J,h⟩ := s a (fun _ => p) (p.test.comp measurable_snd) r hr η e
  exact ⟨b,J.pull (f := fun t => ((),t)) (measurable_const.prodMk measurable_id),h ()⟩

/-- Select each row separately. A Borel coordinate choice is enough. -/
def selected (p : ℕ → Kernel E) {k : X → ℕ} (m : Measurable k) : Kernel E where
  p x y := (p (k x)).p x y
  test := by
    have t : Measurable (fun z : (X × X) × ℕ => (p z.2).p z.1.1 z.1.2) :=
      measurable_from_prod_countable_left (fun i => (p i).test)
    exact t.comp (measurable_id.prodMk (m.comp measurable_fst))
  pos x := (p (k x)).pos x
  total x := (p (k x)).total x
  sub x := (p (k x)).sub x

theorem select_stage (B : Geometry E) (s : ParametricSampling B) (a : Source)
    (p : ℕ → Kernel E) {k : a.Ω × X → ℕ} (m : Measurable k) (n : ℕ) :
    ∃ (b : Source) (J : Random E (a.Ω × b.Ω)), ∀ ω x y, y ∈ B.W (n+1) x →
      k (ω,x) = k (ω,y) → (p (k (ω,x))).defect x y ≤ err n →
        b.μ.real {t | (ω,t) ∈ J.cut x y} ≤ 2 * err n := by
  let q (ω : a.Ω) := selected p (m.comp (measurable_const (a := ω) |>.prodMk measurable_id))
  have joint : Measurable fun z : a.Ω × X × X => (q z.1).p z.2.1 z.2.2 := by
    have t : Measurable (fun z : (X × X) × ℕ => (p z.2).p z.1.1 z.1.2) :=
      measurable_from_prod_countable_left (fun i => (p i).test)
    exact t.comp (measurable_snd.prodMk
      (m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
  obtain ⟨b,J,h⟩ := s a q joint (n+1) (by omega) _ (err_pos n)
  refine ⟨b,J,?_⟩
  intro ω x y l same e
  have eq : (q ω).defect x y = (p (k (ω,x))).defect x y := by
    change (∑' z, |(p (k (ω,x))).p x z - (p (k (ω,y))).p y z|) = _
    rw [← same]
    rfl
  have good := h ω x y l
  rw [eq] at good
  linarith [phi_le ((p (k (ω,x))).defect_nonneg x y)]

/-- The initial exceptional segment is allowed to depend on the original outcome. -/
theorem few_errors {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (e : ∀ᶠ n in atTop, μ.real (A n) ≤ 2 * err n) :
    ∀ᵐ t ∂μ, ∀ᶠ n in atTop, t ∉ A n := by
  have sm : Summable err := by
    apply (summable_nat_add_iff 1).mp
    simpa only [zero_add] using (err_sum 0).summable
  obtain ⟨k,hk⟩ := eventually_atTop.mp e
  have tailSum := (summable_nat_add_iff k).mpr (sm.mul_left 2)
  have finite : Summable fun j => μ.real (A j) := by
    apply (summable_nat_add_iff k).mp
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun j => hk (j+k) (by omega)) tailSum
  apply ae_eventually_notMem
  have eq := ENNReal.ofReal_tsum_of_nonneg
    (f := fun j => μ.real (A j)) (fun _ => measureReal_nonneg) finite
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at eq
  rw [← eq]
  exact ENNReal.ofReal_ne_top

/-- Fubini is applied after the almost-sure calculation in each good fiber,
so no common deterministic cutoff is needed. -/
theorem combine (a : Source) (b : ℕ → Source)
    (J : ∀ n, Random E (a.Ω × (b n).Ω))
    (good : ∀ x y, E.r x y → ∀ᵐ ω ∂a.μ, ∀ᶠ n in atTop,
      (b n).μ.real {t | (ω,t) ∈ (J n).cut x y} ≤ 2 * err n) : JoinedStages E := by
  let c := Source.stages b
  let d := a.pair c
  let f (n : ℕ) (w : c.Ω) : (b n).Ω := w n
  have hf (n) : MeasurePreserving (f n) c.μ (b n).μ :=
    measurePreserving_eval_infinitePi (fun i => (b i).μ) n
  let K (n : ℕ) : Random E (a.Ω × c.Ω) :=
    (J n).pull (measurable_fst.prodMk ((hf n).measurable.comp measurable_snd))
  refine ⟨d,tail K,tail_increasing K,(increasing_iff d.μ _ (tail_increasing K)).mpr (tail_join ?_)⟩
  intro x y e
  have event : MeasurableSet {z : a.Ω × c.Ω | ∀ᶠ n in atTop, ((K n).part z).r x y} := by
    simp only [eventually_atTop]
    exact (Measurable.exists fun i : ℕ => Measurable.forall fun n : ℕ =>
      (measurable_const (a := i ≤ n)).imp
      ((K n).test.comp (measurable_id.prodMk (measurable_const (a := (x,y)))))).setOf
  apply (Measure.ae_prod_iff_ae_ae (μ := a.μ) (ν := c.μ) event).mpr
  filter_upwards [good x y e] with ω hω
  let A (n) := {t : c.Ω | (ω,t) ∈ (K n).cut x y}
  have est : ∀ᶠ n in atTop, c.μ.real (A n) ≤ 2 * err n := by
    filter_upwards [hω] with n hn
    have m : MeasurableSet {t : (b n).Ω | (ω,t) ∈ (J n).cut x y} :=
      ((J n).cut_measurable x y).preimage (measurable_const.prodMk measurable_id)
    exact ((hf n).measureReal_preimage m.nullMeasurableSet).le.trans hn
  filter_upwards [few_errors c.μ A est] with t ht
  exact ht.mono fun _ hn => not_not.mp hn

theorem theoremC_31 {B : Geometry E} (s : ParametricSampling B) (h : OneBound B) :
    JoinedStages E := by
  obtain ⟨p,f,_,ready,a,g,mg,dom,coh⟩ := h
  let k (n : ℕ) (u : a.Ω × X) := max 1 (g u n)
  have mk (n) : Measurable (k n) := measurable_const.max (mg.eval (a := n))
  choose b J e using fun n => select_stage B s a p (mk n) n
  apply combine a b J
  intro x y r
  filter_upwards [dom x,coh x y r] with ω hω hxy
  filter_upwards [hω,hxy,B.large _ _ r] with n lower eq inB
  have l := B.mono (Nat.le_succ n) inB
  exact e n ω x y l (by simp [k,eq])
    ((ready x n).1.2 _ (lower.trans (le_max_right _ _)) y l)

/-- Theorem C, with the parameterized single-scale input needed only for 3 → 1. -/
theorem theoremC [StandardBorelSpace X] (B : Geometry E) (s : ParametricSampling B) :
    (JoinedStages E ↔ Amenable E ∧ AllBounds E) ∧
    ((Amenable E ∧ AllBounds E) ↔ OneBound B) := by
  have f := theoremC_12 B.listed.some
  have g := theoremC_23 B
  have k := theoremC_31 s
  exact ⟨⟨f,fun h => k (g h)⟩,⟨g,fun h => f (k h)⟩⟩

end RandomFinitePartitions
