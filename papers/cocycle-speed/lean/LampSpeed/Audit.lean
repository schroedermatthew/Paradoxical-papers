import LampSpeed.Almost
import LampSpeed.Commensurable
import LampSpeed.Example
import LampSpeed.Orbit
import LampSpeed.Opposite
import LampSpeed.RankZero

/-! Concrete rank tests and an axiom inventory. Run the project checker
as well to replay all declarations in both local libraries. -/

open MeasureTheory LampSpeed.Strip LampSpeed.Wreath
noncomputable section
namespace LampSpeed

/-- Theorem A has actual instances at equality even with fractional speed. -/
example : ∃ (X : Type) (_ : MeasurableSpace X) (_ : MulAction (Wreath (Fin 1 → R)) X)
    (μ : Measure X) (t : Transport (Wreath (Fin 1 → R)) (Fin 2 → R) μ),
    IsProbabilityMeasure μ ∧ (∀ w, t.Moment w) ∧ 2 * |t.mean tau| = 1 := by
  obtain ⟨X,m,act,μ,t,_,hp,_,_,hm,_,hle,hlt⟩ := attained 1 2 (by decide) (by decide)
  exact ⟨X,m,act,μ,t,hp,hm,by simpa using le_antisymm (not_lt.mp hlt) hle⟩

/-- A strict strengthening would reject this realized pair. -/
example : ∃ (X : Type) (_ : MeasurableSpace X) (_ : MulAction (Wreath (Fin 2 → R)) X)
    (μ : Measure X) (t : Transport (Wreath (Fin 2 → R)) (Fin 1 → R) μ),
    IsProbabilityMeasure μ ∧ (∀ w, t.Moment w) ∧ ¬ 2 < |t.mean tau| := by
  obtain ⟨X,m,act,μ,t,_,hp,_,_,hm,_,_,hlt⟩ := attained 2 1 (by decide) (by decide)
  exact ⟨X,m,act,μ,t,hp,hm,by simpa using hlt⟩

example : ¬ (∀ g, RankZero.transport.mean g = RankZero.transport.mean tau * g.ht) :=
  RankZero.counterexample.2.2.2.2.2.2

example : Phase.carry (Phase.tau 2) (Phase.base 2 1) = 2 := Phase.rank_two_one _

example : ∃ p : Phase.Orbit 2 5, Phase.code (Phase.tau 2) p = 1 ∧
    Phase.label (Phase.rot (Phase.tau 2) p) ≠ Phase.label p := Phase.small_shift (by decide) (by decide)

#print axioms Strip.rank_fraction
#print axioms Strip.rank_free_cyclic
#print axioms orbit_map
#print axioms orbit_kernel
#print axioms Phase.commensurable
#print axioms Strip.lemma1_quotient
#print axioms Wreath.lemma2_words
#print axioms path_capacity
#print axioms Wreath.recover
#print axioms Walk.skew_ergodic
#print axioms Walk.lemma3
#print axioms Transport.lemma3
#print axioms Transport.trials
#print axioms first_limit
#print axioms drift_bound
#print axioms theoremA
#print axioms theoremA_ae
#print axioms zero_target_impossible
#print axioms all_drifts
#print axioms theoremB
#print axioms attained
#print axioms RankZero.counterexample
#print axioms Opposite.nonergodic_example
#print axioms Phase.small_shift
#print axioms Phase.constant_label_kernel
#print axioms Phase.no_unit_change
#print axioms Binary.quotientEquiv
#print axioms Binary.encoding
#print axioms Binary.infinite_mean
#print axioms rightFolner
#print axioms ae_partitions
#print axioms restrict_free
#print axioms Binary.nonintegrable

end LampSpeed
