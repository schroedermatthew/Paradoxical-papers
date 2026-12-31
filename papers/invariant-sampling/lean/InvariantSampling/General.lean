import InvariantSampling.EnumerationAll
import InvariantSampling.Dichotomy
import InvariantSampling.Statements

/-! Theorems B and C with only the manuscript hypotheses. -/
namespace InvariantSampling.CountableBorel

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (h : CountableBorel E)
include h

theorem identity_first : ∃ a : Enumeration E, ∀ x, a.T 0 x = x := by
  obtain ⟨a⟩ := h.listed
  obtain ⟨b,hb,_⟩ := a.involutions
  exact ⟨b,hb⟩

theorem dichotomy : Menus.GlimmEffros E := by
  obtain ⟨a⟩ := h.listed
  exact a.glimmEffros

theorem classifier : Classifiable E ↔ Menus.Smooth E := smooth_iff h.dichotomy

theorem theoremB (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) :
    List.TFAE [Classifiable E, Menus.Answers E, Menus.MenusWork E k] := by
  obtain ⟨a⟩ := h.listed
  exact InvariantSampling.theoremB a h.dichotomy k hk

theorem bounded : Classifiable E ↔
    ∀ u : ℕ → X → ℕ, (∀ n, Measurable (u n)) → Bounded E u := by
  obtain ⟨a⟩ := h.listed
  exact bounded_criterion a h.dichotomy

theorem theoremC (ha : ∃ r : Rows E, Witness r) (L : IntervalLoss) :
    Classifiable E ↔ ∀ r : Rows E, Witness r → RandomSuccess r L.extend := by
  obtain ⟨a⟩ := h.listed
  exact theoremC_interval a h.dichotomy ha L

theorem uniform (ha : ∃ r : Rows E, Witness r) (ns : ¬ Classifiable E) :
    ∃ p : Rows E, Witness p ∧ ∀ L : IntervalLoss, ¬ RandomSuccess p L.extend := by
  obtain ⟨a⟩ := h.listed
  obtain ⟨p,hp,bad⟩ := theoremC_uniform a h.dichotomy ha (mt h.classifier.mpr ns)
  exact ⟨p,hp,fun L => bad L.extend⟩

end InvariantSampling.CountableBorel

#print axioms InvariantSampling.CountableBorel.identity_first
#print axioms InvariantSampling.CountableBorel.dichotomy
#print axioms InvariantSampling.CountableBorel.theoremB
#print axioms InvariantSampling.CountableBorel.bounded
#print axioms InvariantSampling.CountableBorel.theoremC
#print axioms InvariantSampling.CountableBorel.uniform
