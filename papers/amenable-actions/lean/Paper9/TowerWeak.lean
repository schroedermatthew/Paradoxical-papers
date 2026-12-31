import Paper9.TowerAverage

/-! §7.2. A schedule testing just clopen coboundaries, with no
capture condition. Limits of class probabilities already enforce
invariance, so this schedule suffices for the averaging lemma. -/
open Set MeasureTheory Topology Filter TopologicalSpace
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [Countable G] [MetricSpace X] [CompactSpace X]
    [Nonempty X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [BorelSpace X] {R : X → X → Prop}

omit [ContinuousConstSMul G X] [BorelSpace X] [Nonempty X] in
lemma test_sequence (hr : GTower G R) (sm : Smoothing G X) :
    ∃ F : ℕ → X → X → Prop, (∀ n, GTower G (F n)) ∧ F 0 = R ∧
      (∀ n, F n ≤ F (n+1)) ∧
      ∀ g : G, ∀ U : Set X, IsClopen U → ∀ j, ∃ n, Balanced (F n) g U (err j) := by
  let : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨p,hp⟩ := (countable_univ (α := G × Clopens X)).exists_eq_range univ_nonempty
  let V := {T : X → X → Prop // GTower G T}
  let a (i : ℕ) := (p i.unpair.1).1
  let b (i : ℕ) := (p i.unpair.1).2
  let d (i : ℕ) := err i.unpair.2
  have step (i : ℕ) (T : V) : ∃ S : V, T.val ≤ S.val ∧ Balanced S.val (a i) (b i) (d i) := by
    obtain ⟨Q,hQ,le,bal⟩ := sm T.property (a i) (b i) (b i).isClopen (d i) (err_pos _) (err_lt _)
    exact ⟨⟨Q,hQ⟩,le,bal⟩
  choose f hf using step
  let t := Nat.rec (motive := fun _ => V) ⟨R,hr⟩ f
  refine ⟨fun n => (t n).val,fun n => (t n).property,rfl,fun n => (hf n (t n)).1,?_⟩
  intro g U h j
  have m : (g,(⟨U,h⟩ : Clopens X)) ∈ range p := hp ▸ mem_univ _
  obtain ⟨i,hi⟩ := m
  refine ⟨Nat.pair i j + 1,?_⟩
  simpa only [a,b,d,Nat.unpair_pair,hi] using! (hf (Nat.pair i j) (t (Nat.pair i j))).2

lemma average_of_smoothing (hr : GTower G R) (sm : Smoothing G X) (f : C(X,ℝ))
    (zero : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      (∫ y, f y ∂μ) = 0) {ε : ℝ} (p : 0 < ε) :
    ∃ T : X → X → Prop, ∃ t : GTower G T, R ≤ T ∧
      ∀ x, |(∑ y ∈ (fin t.tower x).toFinset, f y) / (fiber T x).ncard| < ε := by
  obtain ⟨F,t,hF,incl,test⟩ := test_sequence hr sm
  have inc : Monotone F := monotone_nat_of_le_succ incl
  by_contra! no
  choose x bad using fun i => no _ (t i) (hF ▸ inc (Nat.zero_le i))
  let z (i) := sample (t i).tower (x i)
  obtain ⟨ν,u,hu,lim⟩ := CompactSpace.tendsto_subseq z
  have iv (i) : Invariant (F i) (z i : Measure X) := by
    obtain ⟨C,c,m,cov⟩ := charts (t i).tower
    apply invariant_charts (t i).tower.equiv c.countable cov
    exact fun g hg => congrArg (fun a : ProbabilityMeasure X => (a : Measure X))
      (sample_map (t i).tower (x i) g (m _ hg))
  have inv : SMulInvariantMeasure G X (ν : Measure X) := by
    apply invariant_limit (f := fun _ : ℕ => ν) tendsto_const_nhds
      (d := fun _ => (0 : ℝ)) tendsto_const_nhds
    intro g U a
    let V := (fun w => g • w) ⁻¹' U
    have b : IsClopen V := a.preimage (continuous_const_smul g)
    have q : (ν : Measure X).real V ≤ (ν : Measure X).real U := by
      by_contra! n
      obtain ⟨j,hj⟩ := err_small (sub_pos.mpr n)
      obtain ⟨i,e⟩ := test g U a j
      have lb := (clopen_limit lim b).sub (clopen_limit lim a)
      have low := lb.eventually_const_lt hj
      obtain ⟨r,lt,le⟩ := (low.and (hu.tendsto_atTop.eventually (eventually_ge_atTop i))).exists
      apply lt.not_ge
      have iv' : Invariant (F i) (z (u r) : Measure X) := fun D m f k a q =>
        iv _ D m f k a (fun y => inc le _ _ (q y))
      exact (abs_le.mp (e _ inferInstance iv')).2
    exact Eventually.of_forall fun _ => by simpa only [add_zero] using q
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim
    (BoundedContinuousFunction.mkOfCompact f)).abs
  have y : |(∫ w, f w ∂(ν : Measure X))| < ε := by rw [zero _ inferInstance inv,abs_zero]; exact p
  obtain ⟨i,hi⟩ := (h.eventually_lt_const y).exists
  change |(∫ w, f w ∂(sample (t (u i)).tower (x (u i)) : Measure X))| < ε at hi
  rw [class_average] at hi
  exact hi.not_ge (bad _)

end Paper9.Tower
