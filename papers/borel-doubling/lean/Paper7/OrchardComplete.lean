import Paper7.OrchardJoin

/-! # Paper 7 §13.2. Word-dependent completion of the stationary interior

A single measurable assignment of rooted trees works at every interior
vertex. Only the responses at actual reserved edges are used.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper7.Bundle Paper2.EdgeGame Classical

namespace Paper7.TreeGame.Orchard
open Port

variable {n : ℕ} (P : Templates n) (p : EdgeField n)
    (R : List Bool → Palette n → X n → Prop)

/-- Prior to taking expectations, exterior flows are known to be
nonpositive. Their vanishing will supply the prescribed properties. -/
structure Completion where
  z : Ω n → X n
  measurable : Measurable z
  star_eq : ∀ x, star (z x) = P.label x
  project : ∀ x i, P.inner x i → z (P.go i x) = turn i (z x)
  outlet : ∀ x i, ¬ P.inner x i →
    p i (turn i (z x)) ≤ 0 ∧ (p i (turn i (z x)) = 0 → R (Port.word x) i (turn i (z x)))

variable [NeZero n]

/-- The type is the finite word, with its discrete measurable structure. -/
theorem complete (hn : 2 ≤ n)
    (resp : ∀ w i, ∃ f : Stream → Stream, Causal f ∧
      ∀ a, let y := head i a (f a)
           p i y ≤ 0 ∧ (p i y = 0 → R w i y)) :
    Nonempty (Completion P p R) := by
  choose f hf play using resp
  have mw : Measurable (Port.word (n := n)) := measurable_subtypeVal.fst.fst
  obtain ⟨z,mz,hs,step,port⟩ := Network.joined_by_type P.label P.go
    (fun x i => ∃ y, P.Adj i x y) Port.word P.meas_label P.go_meas
    (fun i => (Bundle.graph _ (P.meas_adj i) (fun _ _ _ h k => Templates.Adj.unique h k)).1)
    (fun w => mw (measurableSet_singleton w))
    (fun x i h => by
      have a := (P.travel i x).resolve_right fun e => e.1 h
      exact ⟨⟨_,a.symm⟩,P.inverse i x,a.opposite⟩)
    f hf
  refine ⟨z,mz,hs,?_,?_⟩
  · intro x i h
    rcases P.travel i x with a|a
    · exact (step _ _ ⟨_,a⟩).symm
    · rw [a.2,absent (by rw [hs]; exact h.resolve_left a.1)]
  · intro x i h
    have ho := P.exterior hn h
    obtain ⟨a,ha⟩ := port x i (.inr ho) (fun e => h (.inl e))
    have hr : (P.label x).role i = false := decide_eq_false fun e => (P.label x).unique e ho
    rw [hr] at ha
    have eq : head i a (f (Port.word x) i a) = turn i (z x) := by
      rw [← ha]
      simp [atEnd,invol i _]
    rw [← eq]
    exact play (Port.word x) i a

end Paper7.TreeGame.Orchard
