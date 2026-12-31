import Mathlib.Topology.LocallyConstant.Basic
import Paper7.PairMatching

/-!
# Paper 7, §8.2. Regularity of the matching

Truncate the upward recursion at depth n and use the nth approximant of the
parent label throughout the computation. Even when the approximants have
cycles, the output stabilizes at each point by induction on the true rank.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {I X : Type*} [Fintype I] [LinearOrder I]

def readStage (z : I → I × Finset I) : Finset I :=
  Finset.univ.filter fun i => (z i).1 = i ∧ (z i).2.card % 2 = 0

def stage (g : I → X ≃ X) (a : X → I) : ℕ → X → Finset I
  | 0, _ => ∅
  | n+1, x => readStage fun i => (a ((g i).symm x), stage g a n ((g i).symm x))

theorem stage_limit (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (b : ℕ → X → I)
    (hb : ∀ x, ∀ᶠ n in atTop, b n x = a x) (x : X) :
    ∀ᶠ n in atTop, ∀ k, r x < k → stage g (b n) k x = oddChildren g a x := by
  induction x using WellFounded.induction (measure r).wf with
  | h x ih =>
    suffices h : ∀ᶠ n in atTop, ∀ i : I, b n ((g i).symm x) = a ((g i).symm x) ∧
         (a ((g i).symm x) = i → ∀ k, r ((g i).symm x) < k →
            stage g (b n) k ((g i).symm x) = oddChildren g a ((g i).symm x)) by
      filter_upwards [h] with n hn
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        ext i
        simp only [stage, readStage, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_oddChildren g a r hr, (hn i).1]
        refine and_congr_right fun ha => ?_
        have hlt := hr ((g i).symm x)
        rw [parent_of_input (mem_inputs.mpr ha)] at hlt
        rw [(hn i).2 ha k (by omega)]
    apply eventually_all.mpr
    intro i
    by_cases ha : a ((g i).symm x) = i
    · have hr' := hr ((g i).symm x)
      rw [parent_of_input (mem_inputs.mpr ha)] at hr'
      filter_upwards [hb ((g i).symm x), ih _ hr'] with n hn hn'
      exact ⟨hn, fun _ => hn'⟩
    · filter_upwards [hb ((g i).symm x)] with n hn
      exact ⟨hn, fun h => (ha h).elim⟩

def readRoute (z : I × (Option I → Finset I)) : Word I :=
  let j := if (z.2 none).card % 2 = 0 then some z.1 else none
  (j, exchange (z.2 j) j)

def approx (g : I → X ≃ X) (b : ℕ → X → I) (n : ℕ) (x : X) : Word I :=
  route g (b n) (stage g (b n) n) x

theorem route_limit (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (b : ℕ → X → I)
    (hb : ∀ x, ∀ᶠ n in atTop, b n x = a x) (x : X) :
    ∀ᶠ n in atTop, approx g b n x = route g a (oddChildren g a) x := by
  have hstage : ∀ y, ∀ᶠ n in atTop, stage g (b n) n y = oddChildren g a y := by
    intro y
    filter_upwards [stage_limit g a r hr b hb y, eventually_gt_atTop (r y)] with n hn h
    exact hn n h
  filter_upwards [hb x, eventually_all.mpr (fun i : Option I => hstage (go g i x))] with n h1 h2
  have he : (b n x, fun i => stage g (b n) n (go g i x)) =
      (a x, fun i => oddChildren g a (go g i x)) := Prod.ext h1 (funext h2)
  exact congrArg readRoute he

section Topology

variable [TopologicalSpace X]

theorem local_table {J Y : Type*} [Finite J] (f : X → J → Y)
    (h : ∀ i, IsLocallyConstant (fun x => f x i)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [eventually_all.mpr
    (fun i => (IsLocallyConstant.iff_eventually_eq _).mp (h i) x)] with y hy
  exact funext hy

theorem stage_local (g : I → X ≃ X) (hg : ∀ i, Continuous (g i).symm)
    (a : X → I) (ha : IsLocallyConstant a) (n : ℕ) :
    IsLocallyConstant (stage g a n) := by
  induction n with
  | zero =>
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Eventually.of_forall fun _ => rfl
  | succ n ih =>
    exact (local_table (fun x i => (a ((g i).symm x), stage g a n ((g i).symm x)))
      (fun i => (ha.prodMk ih).comp_continuous (hg i))).comp readStage

/-- The word choices are a pointwise limit of locally constant choices, i.e.
Baire class one for the discrete topology on the words. -/
theorem pairing_baire_one (g : I → X ≃ X) (hg : ∀ i, Continuous (g i))
    (hg' : ∀ i, Continuous (g i).symm) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (b : ℕ → X → I)
    (hl : ∀ n, IsLocallyConstant (b n)) (hb : ∀ x, ∀ᶠ n in atTop, b n x = a x) :
    ∃ w : X → Word I, (∃ u : ℕ → X → Word I, (∀ n, IsLocallyConstant (u n)) ∧
        ∀ x, ∀ᶠ n in atTop, u n x = w x) ∧
      Function.Involutive (fun x => eval g (w x) x) ∧ ∀ x, eval g (w x) x ≠ x := by
  refine ⟨_, ⟨approx g b, ?_, route_limit g a r hr b hb⟩, pairing g a r hr⟩
  intro n
  have h : ∀ i, Continuous (go g i) := by rintro (_ | i); exact continuous_id; exact hg i
  exact ((hl n).prodMk (local_table (fun x i => stage g (b n) n (go g i x))
    (fun i => (stage_local g hg' _ (hl n) n).comp_continuous (h i)))).comp readRoute

end Topology

end Paper7.Pairing

