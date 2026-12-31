import FiniteDeadlines.Dimension
import FiniteDeadlines.Merger

/-! # §4. Theorem C for either score with Borel point-dependent Reiter sequences -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]


variable [StandardBorelSpace X] [Countable G] [MeasurableConstSMul G X]

/-- §4, converse with Borel coordinate weights. Both samples and schedules
may depend on the point and need only agree eventually on each orbit pair. -/
theorem pointwise_maximum (B : Balls G) {μ : ℕ → X → Sample G}
    (m : ∀ n, Coordinates (μ n)) (r : ∀ x, Reiter fun n => μ n x)
    (same : ∀ ⦃x y⦄, orbitRel G X x y → ∀ᶠ n in atTop, μ n x = μ n y)
    (P : ℕ → Setoid X) (adm : ∀ i, Admissible G (P i))
    (t : ℕ → X → ℕ) (mt : ∀ n, Measurable (t n)) (ag : Agrees G t)
    (low : ∀ x, 0 < liminf (fun n => (μ n x).M (P (t n x)) x) atTop) :
    Hyperfinite G X := by
  have mm (n : ℕ) : Measurable fun x => (μ n x).M (P (t n x)) x :=
    vary (mt n) (f := fun i x => (μ n x).M (P i) x) fun i =>
      (m n).maximum (adm i).test measurable_id
  have inv (x y : X) (e : orbitRel G X x y) :
      liminf (fun n => (μ n x).M (P (t n x)) x) atTop =
      liminf (fun n => (μ n y).M (P (t n y)) y) atTop := by
    refine (entry_invariant (r x) (fun n => P (t n x)) e).trans ?_
    apply liminf_congr
    obtain ⟨N,hN⟩ := ag e
    filter_upwards [same e,eventually_ge_atTop N] with n hn h
    simp only [score,hn,hN n h,Bool.false_eq_true,ite_false]
  obtain ⟨d,md,fix,success⟩ := pieces G _ mm low inv
  choose b size using fun i => (adm i).size
  exact Data.hyperfinite ⟨B,μ,m,same,r,P,fun i => (adm i).test,b,size,t,mt,ag,d,md,fix,success⟩

/-- The printed fixed-sample converse is a specialization. -/
theorem theoremC_converse (B : Balls G) {μ : ℕ → Sample G} (r : Reiter μ)
    (P : ℕ → Setoid X) (adm : ∀ i, Admissible G (P i))
    (t : ℕ → X → ℕ) (mt : ∀ n, Measurable (t n)) (ag : Agrees G t)
    (low : ∀ x, 0 < liminf (fun n => (μ n).M (P (t n x)) x) atTop) :
    Hyperfinite G X :=
  pointwise_maximum B (μ := fun n _ => μ n) (fun _ _ => measurable_const)
    (fun _ => r) (fun {_ _} _ => Eventually.of_forall fun _ => rfl) P adm t mt ag low

omit [MeasurableSpace X] [StandardBorelSpace X] [Countable G] [MeasurableConstSMul G X] in
theorem to_maximum {μ : ℕ → Sample G} (q : Bool) (P : ℕ → Setoid X)
    (t : ℕ → X → ℕ) (x : X)
    (h : 0 < liminf (fun n => score q (μ n) (P (t n x)) x) atTop) :
    0 < liminf (fun n => (μ n).M (P (t n x)) x) atTop := by
  obtain ⟨a,pa,ha⟩ := positive_tail h
  have hi : ∀ᶠ n in atTop, (μ n).M (P (t n x)) x ≤ 1 :=
    Eventually.of_forall fun n => (score_range q _ _ _).2.2
  exact pa.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hi)
    (ha.mono fun n hn => hn.trans (score_range ..).2.1))

/-- §4 extension of Theorem C with either score. -/
theorem theoremC_pointwise (B : Balls G) {μ : ℕ → X → Sample G}
    (m : ∀ n g, Measurable fun x => (μ n x).weight g) (r : ∀ x, Reiter fun n => μ n x)
    (same : ∀ ⦃x y⦄, orbitRel G X x y → ∀ᶠ n in atTop, μ n x = μ n y)
    (q : Bool) (P : ℕ → Setoid X) (adm : ∀ i, Admissible G (P i))
    (t : ℕ → X → ℕ) (mt : ∀ n, Measurable (t n)) (ag : Agrees G t)
    (low : ∀ x, 0 < liminf (fun n => score q (μ n x) (P (t n x)) x) atTop) :
    Hyperfinite G X :=
  pointwise_maximum B m r same P adm t mt ag
    (fun x => to_maximum (μ := fun n => μ n x) q P t x (low x))

/-- In particular one may pass to subsequences whose indices agree on tails. -/
theorem theoremC_subsequence (B : Balls G) {μ : ℕ → Sample G} (r : Reiter μ)
    (j : ℕ → X → ℕ) (mj : ∀ n, Measurable (j n))
    (cofinal : ∀ x, Tendsto (fun n => j n x) atTop atTop) (aj : Agrees G j)
    (q : Bool) (P : ℕ → Setoid X) (adm : ∀ i, Admissible G (P i))
    (t : ℕ → X → ℕ) (mt : ∀ n, Measurable (t n)) (ag : Agrees G t)
    (low : ∀ x, 0 < liminf (fun n => score q (μ (j n x)) (P (t n x)) x) atTop) :
    Hyperfinite G X := by
  refine theoremC_pointwise B (μ := fun n x => μ (j n x)) ?_ ?_ ?_ q P adm t mt ag low
  · exact fun n g => (measurable_of_countable (fun i => (μ i).weight g)).comp (mj n)
  · exact fun x h ε pos => (cofinal x).eventually (r h ε pos)
  · intro x y o
    obtain ⟨N,hN⟩ := aj o
    exact eventually_atTop.2 ⟨N,fun i hi => congrArg μ (hN i hi)⟩

/-- Theorem C, with false selecting M and true selecting Q. -/
theorem theoremC (B : Balls G) {μ : ℕ → Sample G} (r : Reiter μ) (q : Bool) :
    Hyperfinite G X ↔ ∃ (P : ℕ → Setoid X) (t : ℕ → X → ℕ),
      (∀ i, Admissible G (P i)) ∧ (∀ n, Measurable (t n)) ∧ Agrees G t ∧
      ∀ x, 0 < liminf (fun n => score q (μ n) (P (t n x)) x) atTop := by
  constructor
  · intro hf
    obtain ⟨P,t,h,_,size,mt,_,ag,_,low⟩ := theoremC_forward μ hf
    refine ⟨P,t,fun i => ⟨h.test i,fun _ _ e => h.inside e,i+1,fun x =>
      Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨h.finite i x,size i x⟩⟩,mt,ag,fun x => ?_⟩
    cases q
    · exact (low x).1
    · exact (low x).2
  · rintro ⟨P,t,adm,mt,ag,h⟩
    exact theoremC_converse B r P adm t mt ag (fun x => to_maximum q P t x (h x))

end FiniteDeadlines
