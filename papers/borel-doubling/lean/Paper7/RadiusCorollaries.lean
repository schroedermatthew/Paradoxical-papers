import Paper7.Proposition4
import Paper7.ShortRadius
import Paper7.UniversalTrees
import Paper7.AutoSectionTen

/-! # Paper 7, §§15.4 and 15.6. Exceptional sets and the remaining question

Proposition 4 transfers the lower bounds to the exceptional sets at
every positive radius. The universal question quantifies over n before
choosing a bound for that action.
-/

noncomputable section
open Paper7.Threshold Paper7.TreeGame Paper7.Exceptional
open Paper7.Arrays.Example (Γ T step_mul_self)
open Paper7.Comeager (action SingleMoves)
namespace Paper7.TreeGame
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [MulAction (Γ n) Y]

/-- The same set from Proposition 4 witnesses both the reduction and the bounds. -/
def ExceptionalBounds (n : ℕ) (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y]
    [MulAction (Γ n) Y] : Prop :=
  ∃ (C : Set Y) (inv : ∀ g : Γ n, ∀ x : Y, x ∈ C → g • x ∈ C),
    IsGδ C ∧ IsMeagre Cᶜ ∧ SingleMoves (generator (n := n)) C inv ∧
      Dense Cᶜ ∧ ClosedUnion Cᶜ ∧
      (letI := action Cᶜ (complement_inv inv)
       ∀ r, 1 ≤ r →
         ((∃ f : Y → Y, Within n r f) ↔ ∃ f : ↥Cᶜ → ↥Cᶜ, Within n r f) ∧
         ((∃ f : ↥Cᶜ → ↥Cᶜ, Within n r f) → 3 ≤ r ∧ (3 ≤ n → 4 ≤ r)))

private theorem transfer_bounds (hp : Proposition4 n Y)
    (lo : 3 ≤ least n Y) (hi : 3 ≤ n → 4 ≤ least n Y) : ExceptionalBounds n Y := by
  obtain ⟨C,inv,gd,small,single,dense,closed,reduce⟩ := hp
  refine ⟨C,inv,gd,small,single,dense,closed,fun r hr => ⟨reduce r hr,fun h => ?_⟩⟩
  have e : least n Y ≤ (r : ℕ∞) :=
    iInf_le (fun i : {d : ℕ // ∃ f : Y → Y, Within n d f} => (i.val : ℕ∞))
      ⟨r,(reduce r hr).mpr h⟩
  exact ⟨by exact_mod_cast lo.trans e,fun hn => by exact_mod_cast (hi hn).trans e⟩

/-- §15.4. The lower bounds on the two exceptional sets of §13.3. -/
theorem exceptional_bounds (hn : 2 ≤ n) : ExceptionalBounds n (X n) ∧ ExceptionalBounds n (T n) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,y⟩ := Comeager.proposition4 hn
  obtain ⟨lo,le,_,hi⟩ := theoremC_radii hn
  exact ⟨transfer_bounds x lo hi,transfer_bounds y (lo.trans le) (fun h => (hi h).trans le)⟩

end Paper7.TreeGame

namespace Paper7.Auto
open Paper7.Ordering

/-- §15.6. One bound per tree space, uniform over that space. -/
theorem universal_iff_tree_rays :
    UniversalCompression ↔ ∀ n : ℕ, 2 ≤ n →
      ∃ r : ℕ, Nonempty (Lists.Rays (Within (orbitGraph (generator (n := n)) (X := X n)) r)) := by
  rw [universal_iff_trees,TreeTest]
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  exact theoremC_rays generator (fun i => ⟨i,eq_inv_of_mul_eq_one_left (step_mul_self n i.succ)⟩)
    as_word (fun g => (continuous_const_smul g).measurable)

/-- A negative answer requires excluding every finite radius at a single index. -/
theorem negative_iff_all_radii :
    ¬ UniversalCompression ↔ ∃ n : ℕ, 2 ≤ n ∧
      ∀ r : ℕ, ¬ ∃ f : X n → X n, TreeGame.Within n r f := by
  rw [universal_iff_trees,TreeTest]
  constructor
  · intro fail
    obtain ⟨n,h⟩ := not_forall.mp fail
    obtain ⟨hn,no⟩ := not_imp.mp h
    exact ⟨n,hn,fun r e => no ((within_iff n (X n)
      (fun g => (continuous_const_smul g).measurable)).mpr ⟨r,e⟩)⟩
  · rintro ⟨n,hn,no⟩ all
    obtain ⟨r,h⟩ := (within_iff n (X n)
      (fun g => (continuous_const_smul g).measurable)).mp (all n hn)
    exact no r h

end Paper7.Auto
