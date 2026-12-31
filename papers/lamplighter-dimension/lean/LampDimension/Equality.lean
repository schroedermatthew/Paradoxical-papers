import LampDimension.Bernoulli

/-! # §6.2. No Borel clock list at equality on the free Bernoulli action -/

open Finset
open scoped Classical
noncomputable section
namespace LampDimension.Bernoulli

variable {s P : ℕ} {ε : ℝ} {ι : Type} [Fintype ι] [Nonempty ι]
    {f : ι → free → ℤ}

def marks (s : ℕ) (u : free → ℤ) : Set free :=
  {x | ∀ r : ℤ, -(s:ℤ) ≤ r → r ≤ s → u (t r x) = u x + r}

theorem measurable_marks (s : ℕ) {u : free → ℤ} (m : Measurable u) :
    MeasurableSet (marks s u) := by
  apply Measurable.setOf
  apply Measurable.forall
  intro r
  exact measurable_const.imp (measurable_const.imp
    ((m.comp (act_measurable (T r))).eq ((measurable_of_countable (fun z => z+r)).comp m)))

theorem mark_iff (s : ℕ) (u : free → ℤ) (x : free) (n : ℤ) :
    t n x ∈ marks s u ↔ Good s (fun k => u (t k x)) n := by
  have he (r : ℤ) : t (n+r) x = t r (t n x) := by rw [add_comm,t_add]
  simp only [marks,Set.mem_ofPred_eq,Good,he]

/-- Equality forces a periodic mark set for each clock. The Bernoulli zero-one
law then gives a line with every mark or no marks, both impossible. -/
theorem no_equality (hs : 0 < s) (p : 0 < P) (e : ε < 1)
    (eq : ε*P = 2*(s : ℝ)) (m : ∀ i, Measurable (f i))
    (clocks : ∀ x : free, LineList s P ε (fun i n => f i (t n x))) : False := by
  let i := Classical.arbitrary ι
  have period (x : free) : t P x ∈ marks s (f i) ↔ x ∈ marks s (f i) := by
    have a := (clocks x).periodic e eq 0 i
    rw [← mark_iff,← mark_iff,zero_add,t_zero] at a
    exact a
  obtain ⟨x,h⟩ := period_constant (measurable_marks s (m i)) p period
  have room := (clocks x).room e
  have count := (clocks x).exact_count e eq 0 i
  rcases h with all | none
  · have all' : slots s P (fun n => f i (t n x)) 0 = range P := by
      apply filter_true_of_mem
      intro k _
      exact (mark_iff _ _ _ _).mp (all _)
    rw [all',card_range] at count
    omega
  · have empty : slots s P (fun n => f i (t n x)) 0 = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro k _ a
      exact none _ ((mark_iff _ _ _ _).mpr a)
    rw [empty,card_empty] at count
    omega

/-- Theorem D, necessity for a guarantee covering all actions. It is
enough to require the test on the shift moves of this single free action. -/
theorem theoremD_necessary {step : free → free → ℤ → Prop}
    (hs : 0 < s) (p : 0 < P) (e : ε < 1)
    (incl : ∀ x r, -(s:ℤ) ≤ r → r ≤ s → step x (t r x) r)
    (h : ListReads step ε f) (b : ∀ i, InRange P (f i)) : 2*(s : ℝ) < ε*P := by
  have clocks (x : free) : LineList s P ε (fun i n => f i (t n x)) :=
    h.onLine b (fun n => t n x) (fun n r a c => by
      rw [add_comm n r,t_add]; exact incl _ _ a c)
  obtain ⟨x,hx⟩ := full.exists
  exact lt_of_le_of_ne ((clocks ⟨x,hx⟩).necessary e)
    fun eq => no_equality hs p e eq.symm h.borel clocks

end LampDimension.Bernoulli
