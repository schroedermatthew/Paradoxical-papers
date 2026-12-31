import Paper9.OrbitGClopen

/-! Capture outside a clopen error set. At a free point,
coincidence with a local chart identifies the actual group element. -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG
open Tower Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]


def Clear (R : X → X → Prop) (I : Finset G) (r : ℕ) (x : X) :=
  Captures R I x ∧ r ≤ (fiber R x).ncard

variable [Countable G] [Infinite G]

theorem capture (cap : Capture G X) (free : FreeAE G X)
    (I : Finset G) (r : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ (R : X → X → Prop) (C : Set X), GTower G R ∧ IsClopen C ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
        μ C < ENNReal.ofReal δ) ∧ ∀ x ∉ C, Clear R I r x := by
  classical
  obtain ⟨L,_,fl,card⟩ := (Set.infinite_univ (α := G)).exists_subset_ncard_eq r
  let J := I ∪ fl.toFinset
  obtain ⟨R,hR,miss⟩ := cap J δ pos
  let Z := ⋃ g ∈ ({1}ᶜ : Set G), {x : X | g • x = x}
  have near (x) (z : x ∉ Z) (ok : Captures R J x) : ∀ᶠ y in 𝓝 x, Clear R I r y := by
    have inj : Function.Injective (fun g : G => g • x) := by
      intro a b e
      change a • x = b • x at e
      by_contra h
      exact z (mem_iUnion₂.mpr ⟨a⁻¹*b,show a⁻¹*b ≠ 1 from fun eq =>
        h (inv_mul_eq_one.mp eq),by change (a⁻¹*b) • x = x; rw [mul_smul,← e,inv_smul_smul]⟩)
    have reach : ∀ᶠ y in 𝓝 x, ∀ g ∈ J, R y (g • y) := by
      apply J.eventually_all.mpr
      intro g hg
      obtain ⟨a,e,h⟩ := hR.local_move (ok _ hg)
      rwa [inj e] at h
    have apart : ∀ᶠ y in 𝓝 x, InjOn (fun g : G => g • y) L := by
      unfold InjOn
      refine fl.eventually_all.mpr fun a _ => fl.eventually_all.mpr fun b _ => ?_
      by_cases e : a = b
      · exact Eventually.of_forall fun _ _ => e
      filter_upwards [(isOpen_ne_fun (continuous_const_smul a)
        (continuous_const_smul b)).mem_nhds (show a • x ≠ b • x from fun h => e (inj h))]
        with y h using fun bad => (h bad).elim
    filter_upwards [reach,apart] with y h k
    refine ⟨fun g hg => h _ (Finset.mem_union_left _ hg),?_⟩
    rw [← card,← k.ncard_image]
    apply ncard_le_ncard _ (fin hR.tower y)
    rintro _ ⟨g,hg,rfl⟩
    exact h _ (Finset.mem_union_right _ (fl.mem_toFinset.mpr hg))

  let B := (interior {x | Clear R I r x})ᶜ
  have sub : B ⊆ {x | ¬ Captures R J x} ∪ Z := by
    intro x hx
    by_cases e : x ∈ Z
    · exact .inr e
    exact .inl (fun ok => hx (mem_interior_iff_mem_nhds.mpr (near x e ok)))
  have small (μ : Measure X) (hp : IsProbabilityMeasure μ) (hi : SMulInvariantMeasure G X μ) :
      μ B < ENNReal.ofReal δ := by
    have null : μ Z = 0 :=
      (measure_biUnion_null_iff (Set.to_countable _)).mpr (fun _ h => free μ hp hi _ h)
    have le := (measure_mono (μ := μ) sub).trans (measure_union_le _ _)
    rw [null,add_zero] at le
    exact le.trans_lt (miss μ hp hi)
  obtain ⟨C,hc,bc,h⟩ := enlarge G (show IsClosed B from isOpen_interior.isClosed_compl) small
  exact ⟨R,C,hR,hc,h,fun x hn => interior_subset (s := {x | Clear R I r x})
    (not_not.mp (show x ∉ B from fun k => hn (bc k)))⟩

end Paper9.OrbitG
