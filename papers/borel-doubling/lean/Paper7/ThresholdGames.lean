import Paper7.GameObstruction
import Paper7.ThresholdPaths

/-!
# Paper 7, §§3.2–3.5. Local walks and game scores

A finite list of Borel observations records the orientation of each crossing
and the height of its destination relative to the head. Unused entries have
zero sign. The star consistency hypothesis below describes the remaining
geometric realization required of this code on a simultaneous play.
-/

open Paper2.EdgeGame

noncomputable section
namespace Paper7.Threshold

/-- Borel data for the possible crossing paths, indexed by start and tag. -/
structure Crossings (C : Type*) (R N : ℕ) where
  delta : C → Fin N → Play ℕ × Play ℕ → ℤ
  sign : C → Fin N → Play ℕ × Play ℕ → ℤ
  deltaMeas : ∀ c i, Measurable (delta c i)
  signMeas : ∀ c i, Measurable (sign c i)
  radius : ∀ c i p, -(R:ℤ) ≤ delta c i p ∧ delta c i p ≤ R
  unit : ∀ c i p, -1 ≤ sign c i p ∧ sign c i p ≤ 1

namespace Crossings
variable {C : Type*} {R N : ℕ} (A : Crossings C R N)

def value (t : ℤ) (c : C) (i : Fin N) (p : Play ℕ × Play ℕ) :=
  if A.delta c i p ≤ t then A.sign c i p else 0

def score (t : ℤ) : Score C ℕ := fun c x y => ∑ i, A.value t c i (x,y)

theorem measurable (t : ℤ) (c : C) : Measurable (Function.uncurry (A.score t c)) := by
  have hm (i : Fin N) : Measurable (A.value t c i) :=
    (A.signMeas c i).ite (measurableSet_le (A.deltaMeas c i) measurable_const)
      measurable_const
  have h (s : Finset (Fin N)) : Measurable (fun p => ∑ i ∈ s, A.value t c i p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hm i).add ih
  exact h Finset.univ

theorem bounded (t : ℤ) (c : C) :
    ∃ B : ℤ, ∀ x y, -B ≤ A.score t c x y ∧ A.score t c x y ≤ B := by
  refine ⟨N, fun x y => ?_⟩
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      -1 ≤ A.value t c i (x,y) ∧ A.value t c i (x,y) ≤ 1 := by
    intro i _
    unfold value
    split
    · exact A.unit _ _ _
    · omega
  constructor
  · simpa [score] using Finset.sum_le_sum (fun i hi => (h i hi).1)
  · simpa [score] using Finset.sum_le_sum (fun i hi => (h i hi).2)

/-- Equation (2), below the lower cutoff. -/
theorem low (t : ℤ) (ht : t < -(R:ℤ)) (c : C) (x y : Play ℕ) :
    A.score t c x y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (not_le.mpr (ht.trans_le (A.radius c i (x,y)).1))

/-- Equation (2), at and above the upper cutoff. -/
theorem high (t : ℤ) (ht : (R:ℤ) ≤ t) (c : C) : A.score t c = A.score R c := by
  funext x y
  apply Finset.sum_congr rfl
  intro i _
  have h := (A.radius c i (x,y)).2
  exact (ite_eq_left (h.trans ht)).trans (ite_eq_left h).symm

/-- Condition on the geometric realization. For each simultaneous play one
finite window on an actual tree represents the crossing lists on all the
incident edges. Only individual edge scores are specified. -/
def Realized {n : ℕ} (B : Crossings (Palette n) R N) (k : ℕ) : Prop :=
  ∀ I O : Finset (Palette n), I.card = n → O.card = n+1 → Disjoint I O →
    ∃ v : View (Palette n) ℕ, ∀ u, ∃ (V : Type) (w : Window V (Palette n) k R I O),
      (∀ t i, i ∈ I → B.score t i (branch u i) (center v u i) = w.incoming t i) ∧
      (∀ t i, i ∈ O → B.score t i (center v u i) (branch u i) = w.outgoing t i)

/-- A realized packing has at least n output tags. -/
theorem obstruction {n k : ℕ} (B : Crossings (Palette n) R N)
    (real : B.Realized k) : n ≤ k := by
  apply Paper7.Games.cutoff_games (R := R) B.score B.measurable B.bounded B.low
    (B.high ((R:ℤ)+1) (by omega))
  intro t I O hi ho hd
  obtain ⟨v,hv⟩ := real I O hi ho hd
  refine ⟨v, fun u => ?_⟩
  obtain ⟨V,w,hin,hout⟩ := hv u
  rw [Finset.sum_congr rfl (hin t), Finset.sum_congr rfl (hout (t-1))]
  exact w.cutoff_bound t hd

end Crossings
end Paper7.Threshold
