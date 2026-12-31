import LampQueries.Runtime

/-! # §1. Extended expectations via the tail events of actual computations -/
open MeasureTheory LampQueries.Strategy
open scoped Classical ENNReal
noncomputable section
namespace LampQueries

variable {Ω α : Type} {P : Ω → Strategy α}

theorem Strategy.Run.steps {x : X} {U V : Set W} {p : Strategy α} {k l : ℕ} {y z : α}
    (r : Run x U p k y) (s : Run x V p l z) : k = l := by
  induction r generalizing l with
  | stop h =>
    cases s with
    | stop => rfl
    | read e => rw [e] at h; contradiction
  | read h _ _ ih =>
    cases s with
    | stop e => rw [e] at h; contradiction
    | read e _ r =>
      rw [e] at h
      cases Sum.inr.inj h
      exact congrArg Nat.succ (ih r)

theorem Strategy.Run.enlarge {x : X} {U V : Set W} {p : Strategy α} {k : ℕ} {y : α}
    (r : Run x U p k y) (h : U ⊆ V) : Run x V p k y := by
  induction r with
  | stop m => exact .stop m
  | read e m _ ih => exact .read e (h m) ih

namespace Random

def Q (P : Ω → Strategy α) (z : Ω × X) : ℝ≥0∞ :=
  ⨆ q : ℕ, (exceeds P q).indicator (fun _ => (q:ℝ≥0∞)+1) z

def inner (n : ℕ) := {i : W | wordLength i < n}

def R (P : Ω → Strategy α) (z : Ω × X) : ℝ≥0∞ :=
  ⨆ n : ℕ, (leaves P (inner n)).indicator (fun _ => (n:ℝ≥0∞)) z

theorem cost_Q {z : Ω × X} {U : Set W} {k : ℕ} {y : α} (r : Run z.2 U (P z.1) k y) :
    Q P z = k := by
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases h : z ∈ exceeds P q
    · rw [Set.indicator_of_mem h]
      obtain ⟨l,u,s,e⟩ := h
      rw [r.steps s]
      exact_mod_cast Nat.succ_le_of_lt e
    simp [h]
  cases k with
  | zero => simp
  | succ q =>
    refine le_iSup_of_le q ?_
    have a : z ∈ exceeds P q := ⟨q+1,y,r.enlarge (Set.subset_univ _),by omega⟩
    simp [a]

theorem cost_R {z : Ω × X} {U : Set W} {k : ℕ} {y : α} (r : Run z.2 U (P z.1) k y)
    {b : ℝ} (le : ∀ i ∈ U, (wordLength i:ℝ) ≤ b) :
    R P z ≤ ENNReal.ofReal b := by
  refine iSup_le fun n => ?_
  by_cases h : z ∈ leaves P (inner n)
  · rw [Set.indicator_of_mem h,← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨l,u,s,e⟩ := h
    have bad : ¬ U ⊆ inner n := by
      intro sub
      rw [← r.steps s,← r.unique s] at e
      exact e (r.enlarge sub)
    obtain ⟨i,hi,p⟩ := Set.not_subset.mp bad
    exact le_trans (Nat.cast_le.mpr (le_of_not_gt p)) (le i hi)
  simp [h]

variable [MeasurableSpace Ω] [Countable α]

theorem measurable_Q (m : Chooses P) : Measurable (Q P) :=
  Measurable.iSup fun q => measurable_const.indicator (measurable_exceeds m q)

theorem measurable_R (m : Chooses P) : Measurable (R P) :=
  Measurable.iSup fun n => measurable_const.indicator (measurable_leaves m (inner n))

end Random
end LampQueries
