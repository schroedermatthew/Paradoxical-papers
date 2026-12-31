import Paper9.TowerMeasures

/-! §7.3. The complement of each interior is closed and null.
Condition (B) is used only to turn a local chart for an equal
move into a local chart for the prescribed move. -/

open Set MeasureTheory Topology Filter
namespace Paper9.Tower
open Absorb Embed
namespace Schedule
variable {X G : Type} [MetricSpace X] [MeasurableSpace X] [Group G] [MulAction G X]
    (D : Schedule G X)

def P (g : G) : Set X := {x | D.R x (g • x)}
def Y (g : G) := (interior (D.P g))ᶜ

lemma missing_null (g : G) (μ : Measure X) (hp : IsProbabilityMeasure μ)
    (inv : SMulInvariantMeasure G X μ) : μ (D.P g)ᶜ = 0 := by
  by_contra n
  have pos := ENNReal.toReal_pos n (measure_ne_top μ _)
  obtain ⟨j,hj⟩ := err_small pos
  obtain ⟨k,hk,_⟩ := D.test g _ isClopen_univ j
  have sub : (D.P g)ᶜ ⊆ {x | ¬ Captures (D.T k) {g} x} :=
    fun _ a h => a ⟨k,h g (Finset.mem_singleton_self g)⟩
  have lt := (measure_mono sub).trans_lt (hk μ hp inv)
  have q := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr lt
  rw [ENNReal.toReal_ofReal (err_pos j).le] at q
  exact hj.not_ge q.le

lemma bad_subset (g : G) :
    D.Y g ⊆ (D.P g)ᶜ ∪ ⋃ a : G, frontier {x : X | a • x = x} := by
  intro x hx
  by_cases e : x ∈ D.P g
  · obtain ⟨i,r⟩ := e
    obtain ⟨h,eq,loc⟩ := (D.good i).local_move r
    right
    apply mem_iUnion.mpr
    refine ⟨h⁻¹ * g,subset_closure ?_,?_⟩
    · change (h⁻¹ * g) • x = x
      rw [mul_smul,← eq,inv_smul_smul]
    · intro a
      apply hx
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp a,loc] with z hz tz
      change (h⁻¹ * g) • z = z at hz
      rw [mul_smul,inv_smul_eq_iff] at hz
      exact ⟨i,hz.symm ▸ tz⟩
  · exact Or.inl e

variable [CompactSpace X] [BorelSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul G X] [Countable G]

lemma closed_thin (b : Boundary G X) (g : G) : Thin D.R (D.Y g) := by
  intro μ hp hi
  have inv := D.measures_down hp hi
  exact measure_mono_null (D.bad_subset g) (measure_union_null (D.missing_null g μ hp inv)
    (measure_iUnion_null (b μ hp inv)))

variable [Nonempty X] [PerfectSpace X]

lemma one_set (hm : MulAction.IsMinimal G X) (b : Boundary G X) :
    ∃ C, IsClosed C ∧ Thin D.R C ∧ Supported (Orbit G) D.R C := by
  obtain ⟨p,hp⟩ := (countable_univ (α := G)).exists_eq_range univ_nonempty
  obtain ⟨C,hc,ht,sub⟩ := lemma16 (D.minimal hm) (fun n => D.Y (p n))
    (fun _ => isOpen_interior.isClosed_compl) (fun _ => D.closed_thin b _)
  have miss (x) (g : G) (n : ¬ D.R x (g • x)) : x ∈ sat D.R C := by
    obtain ⟨j,rfl⟩ := (show g ∈ range p by rw [← hp]; exact mem_univ _)
    exact sub j (fun a => n (interior_subset a))
  refine ⟨C,hc,ht,?_⟩
  rintro x _ ⟨g,rfl⟩ n
  refine ⟨miss x g n,miss _ g⁻¹ ?_⟩
  rw [inv_smul_smul]
  exact fun h => n (D.eqv.symm h)

end Schedule

variable {X G : Type} [MetricSpace X] [MeasurableSpace X] [Group G] [MulAction G X]
    [CompactSpace X] [BorelSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]
    [Countable G] [Nonempty X] [PerfectSpace X]

/-- Proposition 20 from the two uniform tower estimates in §§7.1–7.2. -/
theorem proposition20 (hm : MulAction.IsMinimal G X) (b : Boundary G X)
    (cap : Capture G X) (sm : Smoothing G X) :
    ∃ R : X → X → Prop, MinimalAF R ∧ R ≤ Orbit G ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        (Invariant R μ ↔ SMulInvariantMeasure G X μ)) ∧
      ∃ C, IsClosed C ∧ Thin R C ∧ Supported (Orbit G) R C := by
  obtain ⟨D⟩ := schedule cap sm
  exact ⟨D.R,D.minimal hm,D.sub,fun _ hp => ⟨D.measures_down hp,D.measures_up⟩,D.one_set hm b⟩

end Paper9.Tower
