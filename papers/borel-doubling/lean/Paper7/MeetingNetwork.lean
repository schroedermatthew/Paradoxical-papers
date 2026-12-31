import Paper7.MeetingNetworkStep
import Paper7.LayerColor
import Paper7.MeetingLevels

/-!
# Paper 7, §§14.2–14.3. Simultaneous solution on the entire layered graph

The network is indexed by the Borel disjoint union of the finite-orbit
quotients. At each bottom input the exterior game follows the forcing
strategy for that color. Reading arbitrary labels through the quotient
gives precisely the parent list used by the selection recursion.
-/

noncomputable section
open Function Set Classical Paper7.Layer Paper7.Threshold Paper7.Barrier Paper2.EdgeGame
namespace Paper7.TreeGame

theorem build_levels {n : ℕ} [NeZero n] {p : EdgeField n} {g t : X n → Palette n}
    {d : X n → ℕ} (R : Propagation p g t d) : Nonempty (Levels p g) := by
  let : MeasurableSpace (List (Fin (n+1))) := ⊤
  let : MeasurableSingletonClass (List (Fin (n+1))) := ⟨fun _ => trivial⟩
  obtain ⟨C⟩ := coloring (branchMap (n := n)) branchMap_injective
  choose σ win using R.force
  obtain ⟨z,mz,stars,travel,port⟩ := Network.joined_measurable C.star C.step C.inside
    C.measurable_star C.step_meas C.inside_meas C.edges
    (fun k => againstSecond (σ k)) (fun k => causal_first _)
  refine ⟨{
    read := fun w x => z (site branchMap w x)
    color := fun w x => C.out (site branchMap w x)
    mr := fun w => mz.comp (measurable_site _ w)
    mc := fun w i => (C.mout i).comp (measurable_site _ w)
    stable := observe_invariant _ z
    consistent := observe_invariant _ C.out
    unique := fun _ _ => C.out_inj _
    out := ?_
    step := ?_
    bottom := ?_
    parents := ?_ }⟩
  · intro w x c
    rw [stars,C.mem_out]
  · intro w x i
    rw [travel _ _ (C.internal_out _ _),C.out_step,child_site]
  · intro x c hi
    rw [stars] at hi
    obtain ⟨b,rfl⟩ := (C.mem_inc _ _).mp hi
    obtain ⟨a,e⟩ := port _ _ (.inl hi) (C.outside_bottom x b)
    have hr : (C.star (site branchMap [] x)).role (C.inc (site branchMap [] x) b) = true :=
      decide_eq_true hi
    rw [hr] at e
    rw [← e]
    exact win _ a
  · intro w x i c
    rw [stars,C.mem_inc]
    exact Set.ext_iff.mp (C.ranges w i x) c

end Paper7.TreeGame
