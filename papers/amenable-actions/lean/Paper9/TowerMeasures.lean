import Paper9.TowerSchedule
import Mathlib.Dynamics.Minimal

/-! §7.3. The diagonal schedule gives exactly the invariant
probabilities of the action. Every class is dense by applying
this equality to a weak limit of empirical probabilities. -/

open Set MeasureTheory TopologicalSpace Topology Filter ProbabilityTheory
namespace Paper9.Tower.Schedule
open Absorb Embed
variable {X G : Type} [MetricSpace X] [MeasurableSpace X] [Group G]
    [MulAction G X] (D : Schedule G X)

def R (x y : X) := ∃ i, D.T i x y

lemma mono {n m} (h : n ≤ m) : D.T n ≤ D.T m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (D.inc _)

lemma eqv : Equivalence D.R := by
  refine ⟨fun x => ⟨0,(D.good 0).tower.equiv.refl x⟩,?_,?_⟩
  · rintro x y ⟨i,r⟩
    exact ⟨i,(D.good i).tower.equiv.symm r⟩
  · rintro x y z ⟨i,r⟩ ⟨j,s⟩
    exact ⟨max i j,(D.good _).tower.equiv.trans (D.mono (le_max_left _ _) _ _ r)
      (D.mono (le_max_right _ _) _ _ s)⟩

lemma sub : D.R ≤ Orbit G := by
  rintro x y ⟨i,r⟩
  obtain ⟨g,h,_⟩ := (D.good i).local_move r
  exact ⟨g,h⟩

def exhaustion : Exhaustion D.R :=
  ⟨D.T,fun n => (D.good n).tower,fun _ _ h x y => D.mono h x y,fun _ _ => Iff.rfl⟩

variable [CompactSpace X] [BorelSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]

lemma measures_down {μ : Measure X} (hp : IsProbabilityMeasure μ) (h : Invariant D.R μ) :
    SMulInvariantMeasure G X μ := by
  constructor
  intro g U hu
  have eq (B : Set X) (c : IsClopen B) : μ ((fun z => g • z) ⁻¹' B) = μ B := by
    have e (j) : |μ.real ((fun z => g • z) ⁻¹' B) - μ.real B| ≤ err j := by
      obtain ⟨n,_,b⟩ := D.test g _ c j
      exact b μ hp (fun A ma f mf fi mv => h A ma f mf fi (fun x => ⟨n,mv x⟩))
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    by_contra ne
    have p := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨j,hj⟩ := err_small p
    exact hj.not_ge (e j)
  have push : μ.map (fun z => g • z) = μ := by
    apply Measure.ext_of_generateFrom_of_iUnion {s | IsClopen s} (fun _ => univ)
      (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    · exact fun _ a _ b _ => IsClopen.inter a b
    · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩
    · exact fun _ => isClopen_univ
    · exact fun _ => measure_ne_top _ _
    · intro s hs
      rw [Measure.map_apply (continuous_const_smul _).measurable
        (show IsClopen s from hs).isOpen.measurableSet]
      exact eq s hs
  exact (Measure.map_apply (continuous_const_smul _).measurable hu).symm.trans
    (congrArg (fun ν : Measure X => ν U) push)

variable [Countable G] [Nonempty X]

omit [TotallyDisconnectedSpace X] in
lemma measures_up {μ : Measure X} (h : SMulInvariantMeasure G X μ) : Invariant D.R μ := by
  let f (g : G) := Homeomorph.smul (α := X) g
  apply invariant_charts D.eqv (countable_range f)
  · intro x y r
    obtain ⟨g,e⟩ := D.sub x y r
    exact ⟨_,mem_range_self g,e⟩
  · rintro _ ⟨g,rfl⟩
    ext s hs
    rw [Measure.map_apply (f g).continuous.measurable hs]
    exact measure_preimage_smul μ g s

lemma minimal (hm : MulAction.IsMinimal G X) : MinimalAF D.R := by
  refine ⟨⟨D.T,fun n => (D.good n).tower,fun n => D.inc n,fun _ _ => Iff.rfl⟩,?_⟩
  intro x
  let C := closure {y | D.R x y}
  let z (i) := sample (D.good i).tower x
  obtain ⟨μ,u,hu,lim⟩ := CompactSpace.tendsto_subseq z
  have inv := D.measures_down (μ := (μ : Measure X)) inferInstance
    (limit_invariant D.exhaustion D.eqv hu.tendsto_atTop (fun _ => x) lim)
  have full (i) : (z i : Measure X) C = 1 :=
    uniformOn_eq_one_of (fin (D.good i).tower x) ⟨x,(D.good i).tower.equiv.refl x⟩
      (fun y r => subset_closure (show D.R x y from ⟨i,r⟩))
  have one : 1 ≤ (μ : Measure X) C := by
    apply le_trans _ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim
      (show IsClosed C from isClosed_closure))
    exact le_limsup_of_frequently_le (Frequently.of_forall fun i => (full (u i)).symm.le)
  intro y
  by_contra n
  have zero := (prob_compl_eq_zero_iff (show IsClosed C from isClosed_closure).measurableSet).mpr
    (le_antisymm prob_le_one one)
  have null : (μ : Measure X) univ = 0 := by
    rw [← IsOpen.iUnion_preimage_smul G (show IsOpen Cᶜ from isClosed_closure.isOpen_compl) ⟨y,n⟩]
    exact measure_iUnion_null fun g => (measure_preimage_smul _ g _).trans zero
  exact one_ne_zero (measure_univ.symm.trans null)

end Paper9.Tower.Schedule
