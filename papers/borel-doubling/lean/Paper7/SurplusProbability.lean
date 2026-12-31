import Paper7.SurplusPacking
import Paper7.Probability
import Paper7.Rounding

/-!
# Paper 7, §2.2. No invariant probability gives a packing

Apply separation and Riesz representation, round the finite positive divergence
flow, and send slots along the resulting arrows. Clopen rounding gives a clopen
injection, the form needed for the Baire-one proof.
-/

open TopologicalSpace

namespace Paper7.Flow

variable {G X : Type} [Group G] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- §2.2. Borel packing from the action hypothesis alone. -/
theorem surplus_packs (no : ¬ HasProbability G X) : ∃ n, Packs G X (n+1) n := by
  obtain ⟨m,s,u,hu,hp⟩ := positive no
  obtain ⟨a,ha,bound,sur⟩ := round_measurable s u hu hp
  exact packs_of_surplus s a bound sur (fun g => (continuous_const_smul g).measurable) ha

/-- §2.2. Clopen packing in dimension zero. -/
theorem surplus_clopen [ZeroDimensionalSpace X] (no : ¬ HasProbability G X) :
    ∃ n, ∃ l : Code G X (n+1) n, IsLocallyConstant l ∧ Function.Injective (dispatch l) := by
  obtain ⟨m,s,u,hu,hp⟩ := positive no
  obtain ⟨a,ha,bound,sur⟩ := round_locallyConstant s u hu hp
  exact clopen_of_surplus s a bound sur ha

end Paper7.Flow

