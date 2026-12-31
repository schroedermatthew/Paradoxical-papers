import Paper9.OrbitGRadical
import Paper9.OrbitGExceptional

/-! Lemma 33(c). We use the tails of a sequence of distinct conjugates
to avoid enumerating or taking normalizers of stabilizers. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [MeasurableSpace X]

theorem finite_incidence {I : Type} {S : Set I} {A : I → Set X} {μ : Measure X}
    [IsFiniteMeasure μ] {c : ℝ≥0∞} (nc : c ≠ 0) (meas : ∀ i, MeasurableSet (A i))
    (same : ∀ i ∈ S, μ (A i) = c) (fin : ∀ᵐ x ∂μ, {i | x ∈ A i}.Finite) : S.Finite := by
  by_contra bad
  let e := Set.Infinite.natEmbedding S bad
  let f : ℕ → I := fun i => e i
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let B (n : ℕ) := ⋃ k ≥ n, A (f k)
  have meas' (n) : MeasurableSet (B n) := MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => meas _
  have mono : Antitone B := by
    intro n m h x hx
    obtain ⟨k,hk,a⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k,h.trans hk,a⟩
  have lim := tendsto_measure_iInter_atTop (fun n => (meas' n).nullMeasurableSet (μ := μ))
    mono ⟨0,measure_ne_top _ _⟩
  have le : c ≤ μ (⋂ n, B n) := by
    apply ge_of_tendsto lim
    exact Eventually.of_forall fun n => (same (f n) (e n).property).symm.le.trans
      (measure_mono (subset_iUnion₂_of_subset n le_rfl Subset.rfl))
  apply nc
  apply le_bot_iff.mp
  refine le.trans ?_
  rw [show (⊥ : ℝ≥0∞) = 0 from rfl,← measure_empty (μ := μ)]
  apply measure_mono_ae
  filter_upwards [fin] with x h hx
  obtain ⟨n,b⟩ := (h.preimage inj.injOn).bddAbove
  obtain ⟨k,hk,a⟩ := mem_iUnion₂.mp (mem_iInter.mp hx (n+1))
  have hkn := b (show k ∈ f ⁻¹' {i | x ∈ A i} from a)
  exact (Nat.not_succ_le_self n (hk.trans hkn)).elim

variable [MetricSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

theorem radical_fixed (fin : ∀ᵐ x ∂μ, (MulAction.stabilizer G x : Set G).Finite)
    {u : G} (nu : u ∉ radical G) : μ {x : X | u • x = x} = 0 := by
  by_contra nc
  apply nu
  let A (g : G) := {x : X | g • x = x}
  have tor : IsOfFinOrder u := by
    by_contra h
    apply nc
    apply measure_mono_null _ (ae_iff.mp fin)
    intro x hx f
    exact h (tor_sub f hx)
  refine ⟨tor,finite_incidence (A := A) nc
    (fun g => (isClosed_eq (continuous_const_smul g) continuous_id).measurableSet) ?_ fin⟩
  rintro _ ⟨g,rfl⟩
  rw [← measure_preimage_smul μ g (A (g*u*g⁻¹))]
  have e : (fun x => g • x) ⁻¹' A (g*u*g⁻¹) = A u := by
    ext x
    change (g*u*g⁻¹) • g • x = g • x ↔ _
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact (MulAction.injective g).eq_iff
  exact congrArg μ e

theorem lemma33c [Countable G]
    (fin : ∀ᵐ x ∂μ, (MulAction.stabilizer G x : Set G).Finite)
    {g : G} (ng : g ∉ radical G) : μ {x : X | Orb (radical G) x (g • x)} = 0 := by
  let A (u : G) := {x : X | (u⁻¹ * g) • x = x}
  have null (u) (hu : u ∈ radical G) : μ (A u) = 0 :=
    radical_fixed fin fun h => ng (by simpa using (radical G).mul_mem hu h)
  refine measure_mono_null ?_ ((measure_biUnion_null_iff
    (Set.to_countable (radical G : Set G))).mpr null)
  rintro x ⟨u,hu,h⟩
  exact mem_iUnion₂.mpr ⟨u,hu,show (u⁻¹ * g) • x = x by rw [mul_smul,← h,inv_smul_smul]⟩

end Paper9.OrbitG
