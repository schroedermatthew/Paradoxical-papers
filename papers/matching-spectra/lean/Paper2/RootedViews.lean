import Paper2.RootedJoin

/-! Appendix A.3. Only the kinds occurring in the stars need games.
Extend the decoder to all kinds with a dummy result for unused kinds. -/

noncomputable section
open Classical
namespace Paper2.Rooted.Rules
open EdgeGame

variable {C S K : Type} {d : ℕ} {D : Rules C S d} {U : Set K}

namespace Kinds
variable [Finite C] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S] [Nonempty C] (E : D.Kinds U) (h : D.Extendible)

/-- The games indexed by U are live. The others read a dummy symbol. -/
def pad : D.Decoder K where
  tag e := if a : e ∈ U then E.tag ⟨e,a⟩ else Classical.arbitrary C
  play e := if a : e ∈ U then (E.rounds h).decoder.play ⟨e,a⟩ else fun _ => .inr ()
  borel e := by
    split
    · exact (E.rounds h).decoder.borel _
    · exact measurable_const
  start e p t hp := by
    by_cases a : e ∈ U
    · simp only [dite_eq_left a] at hp ⊢
      exact (E.rounds h).decoder.start ⟨e,a⟩ p t hp
    · simp [a] at hp
  left e b v t hp := by
    by_cases a : e ∈ U
    · simp only [dite_eq_left a] at hp ⊢
      exact (E.rounds h).decoder.left ⟨e,a⟩ b v t hp
    · simp [a] at hp
  right e b v t hp := by
    by_cases a : e ∈ U
    · simp only [dite_eq_left a] at hp ⊢
      exact (E.rounds h).decoder.right ⟨e,a⟩ b v t hp
    · simp [a] at hp

theorem pad_play (e : U) (p : Run) :
    (E.pad h).play e.val p = .inl ((E.rounds h).tree e p) := by
  rw [pad]
  simp only [dite_eq_left e.property]
  rfl

theorem pad_tag (e : U) : (E.pad h).tag e.val = E.tag e := by
  simp only [pad,dite_eq_left e.property]

end Kinds

end Paper2.Rooted.Rules
