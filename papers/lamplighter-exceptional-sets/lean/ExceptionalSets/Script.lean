import ExceptionalSets.Visits

/-! # §4.1. Choose one actual word on each ball and retain the visit certificates -/

noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

namespace Script
variable (R : Script T s k f)

/-- Give the old layer its own two chosen paths as the permitted pieces. -/
theorem as_move (ok : ∀ x, P.accepts ((R.word x).edges x)) :
    Move T P s (fun _ _ => True) f k := by
  obtain ⟨v,met,run⟩ := R.slots
  refine ⟨R.metric,v,met,fun x => ?_⟩
  obtain ⟨a,inj,t⟩ := run x
  refine ⟨R.word x,a,inj,?_,fun y hy => ⟨?_,fun i hi => ?_⟩⟩
  · intro y hy
    rw [R.same x y hy]
    exact ok y
  · rw [R.same x y hy,R.finish]
  · exact ⟨(t y hy i hi).1,trivial,(t y hy i hi).2⟩

theorem inverse_metric (R : Script T s k f) (rgt : Function.RightInverse g f) :
    Isometry g := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← R.metric.dist_eq (g x) (g y),rgt x,rgt y]

theorem back (rgt : Function.RightInverse g f) (x y : ℤ_[p]) (hy : y ∈ ball s x) :
    ((R.word (g x)).atTime (R.word (g x)).len).symm y = g y := by
  rw [R.same (g x) (g y) ((metric_ball (R.inverse_metric rgt)).mpr hy)]
  exact (Homeomorph.symm_apply_eq _).mpr (by rw [R.finish,rgt _])

/-- Reverse the very same path, starting at its endpoint. -/
def reverse (rgt : Function.RightInverse g f) : Script T s k g where
  metric := R.inverse_metric rgt
  word x := (R.word (g x)).rev
  same x y h := congrArg Path.rev
    (R.same _ _ ((metric_ball (R.inverse_metric rgt)).mpr h))
  finish x := by rw [Path.rev_end,R.back rgt x x rfl]
  slots := by
    obtain ⟨v,met,run⟩ := R.slots
    refine ⟨fun i => v i ∘ g,fun i => (met i).comp (R.inverse_metric rgt),fun x => ?_⟩
    let w := R.word (g x)
    obtain ⟨a,inj,t⟩ := run (g x)
    refine ⟨fun i => a (w.len-i),?_,fun y hy i _ => ?_⟩
    · intro i hi j hj e
      change i ≤ w.len at hi
      change j ≤ w.len at hj
      have b := inj (show w.len-i ≤ w.len by omega) (show w.len-j ≤ w.len by omega) e
      omega
    · obtain ⟨lt,eq⟩ := t (g y) ((metric_ball (R.inverse_metric rgt)).mpr hy)
        (w.len-i) (Nat.sub_le _ _)
      refine ⟨lt,?_⟩
      simp only [Path.rev,Homeomorph.trans_apply,R.back rgt x y hy,Function.comp_apply]
      exact eq

theorem reverse_edges (rgt : Function.RightInverse g f) (x : ℤ_[p]) :
    ((R.reverse rgt).word x).edges x = backwards ((R.word (g x)).edges (g x)) := by
  change (R.word (g x)).rev.edges x = _
  rw [Path.edges_rev,R.back rgt x x rfl]

end Script
end ExceptionalSets
