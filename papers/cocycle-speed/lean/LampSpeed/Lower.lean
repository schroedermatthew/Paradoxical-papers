import LampSpeed.Trials
import LampSpeed.Multiplicity
import LampSpeed.StripPath
import LampSpeed.Bias
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-! §4. Compare the two counts with a fixed background law, then vary the
law. The constants in the target count do not depend on the digit bound. -/

open MeasureTheory Filter Finset
open LampSpeed.Strip LampSpeed.Wreath LampSpeed.Transport
noncomputable section
namespace LampSpeed

variable {M N X : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [MeasurableSpace X] [MulAction (Wreath M) X] {μ : Measure X} [IsProbabilityMeasure μ]
    (t : Transport (Wreath M) N μ) {r s : ℕ} (z : Fin r → M)
    (hz : Submodule.span R (Set.range z) = ⊤) (gen : Fin s → N)
    (hg : Submodule.span R (Set.range gen) = ⊤)

def wordNorm : NormData N :=
  ⟨length gen hg, length_zero gen hg, length_inv gen hg, length_mul gen hg, height_le gen hg⟩

private lemma compare_counts {A k n E F S J U : ℕ}
    (ha : (2*A+1)^(k*n) ≤ 2*E) (he : E ≤ F * (S * (J+1))) (hs : S ≤ U) :
    (2*A+1)^(k*n) ≤ (2*(F+1)*(J+1))*U := by
  calc
    (2*A+1)^(k*n) ≤ 2*E := ha
    _ ≤ 2*(F*(S*(J+1))) := Nat.mul_le_mul_left _ he
    _ ≤ 2*((F+1)*(U*(J+1))) := by gcongr; omega
    _ = _ := by ring

include hz in
/-- Formula (4) for uniform laws on finite lists with repetitions. -/
theorem drift_bound [Countable M] [Module.Finite R N]
    (hm : t.Moment (wordNorm gen hg)) {k : ℕ} {e : Fin k → M} (he : LinearIndependent R e)
    {I : Type} [Fintype I] [Nonempty I] (Z : I → M) (hZ : Full Z z) :
    (k:ℝ) ≤ rank N * |t.drift Z| := by
  obtain ⟨J,F,hF⟩ := t.large_test
  obtain ⟨B,hB,cost⟩ := t.total_cost _ hm e Z
  obtain ⟨c,D,q,hc,hD,upper⟩ := path_capacity gen hg (b := rank N) rfl
  apply speed_limit (q := q) (B := 8*B) (J := 2*(F.card+1)*(J+1)) hD hc (by positivity)
  intro ε hε A hA
  filter_upwards [t.trials _ hm he Z z hz hZ A (B*A) (by positivity) (cost A hA) ε hε
    (t.Test J F) (t.test_meas _ _) hF] with n hn
  obtain ⟨x,E,g,ha,inj,hgood⟩ := hn
  obtain ⟨S,hS,cover⟩ := upper n (8*B*A*n) (t.drift Z) ε hε
  refine compare_counts ha.le (t.count E g x inj (fun i hi => (hgood i hi).1) ?_) hS
  intro i hi
  obtain ⟨u,⟨hu,hh,hl,ht⟩,heq⟩ := (hgood i hi).2
  rw [← heq]
  exact cover u hu hh hl (by rw [mul_assoc 8 B A]; exact ht)

theorem countable_lamps {r : ℕ} (f : Fin r → M)
    (hf : Submodule.span R (Set.range f) = ⊤) : Countable M := by
  let φ : (Fin r → R) → M := fun a => ∑ j, a j • f j
  have h : Function.Surjective φ := by
    intro x
    exact (Submodule.mem_span_range_iff_exists_fun R).mp (show x ∈ Submodule.span R
      (Set.range f) by rw [hf]; trivial)
  exact h.countable

include hz in
/-- Theorem A. Only the moment assumptions on the shift and chosen lamp
generators are required. In particular no bound on the label or the size
of the almost surely finite kernel is an input. -/
theorem theoremA (hk : 0 < rank M)
    (ht : Integrable (fun x => (length gen hg (t.C tau x) : ℝ)) μ)
    (hl : ∀ j, Integrable (fun x => (length gen hg (t.C (put (z j)) x) : ℝ)) μ) :
    (∀ g, t.mean g = t.mean tau * g.ht) ∧ (rank M:ℝ) ≤ rank N * |t.mean tau| := by
  let : Countable M := countable_lamps z hz
  let : Module.Finite R N := Module.Finite.of_fg_top (by
    rw [← hg]; exact Submodule.fg_span (Set.finite_range _))
  have hm := moment_of_generators t (wordNorm gen hg) z hz ht hl
  obtain ⟨e,he⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := M)
    (show rank M ≤ Module.finrank R M from le_rfl)
  refine t.remove_bias _ hm hk z ?_
  intro I _ _ Z hZ
  exact drift_bound t z hz gen hg hm he Z hZ

include hz in
theorem zero_target_impossible (hk : 0 < rank M) (hb : rank N = 0)
    (ht : Integrable (fun x => (length gen hg (t.C tau x) : ℝ)) μ)
    (hl : ∀ j, Integrable (fun x => (length gen hg (t.C (put (z j)) x) : ℝ)) μ) : False := by
  have h := (theoremA t z hz gen hg hk ht hl).2
  rw [hb, Nat.cast_zero, zero_mul] at h
  exact (show (0:ℝ) < rank M by exact_mod_cast hk).not_ge h

end LampSpeed
