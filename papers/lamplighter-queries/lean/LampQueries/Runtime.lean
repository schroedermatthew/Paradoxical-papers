import LampQueries.Lower

/-! # §1. Measurability, termination, number of queries and largest address -/
open MeasureTheory LampQueries.Strategy
open scoped Classical
noncomputable section
namespace LampQueries.Random

variable {Ω α : Type} [MeasurableSpace Ω] [Countable α] {P : Ω → Strategy α}

def Chooses (P : Ω → Strategy α) :=
  ∀ t y, MeasurableSet {ω | P ω t = y}

def returns (P : Ω → Strategy α) (U : Set W) (k : ℕ) (y : α) :=
  {z : Ω × X | Run z.2 U (P z.1) k y}

omit [Countable α] in
theorem measurable_returns (m : Chooses P) (U : Set W) (k : ℕ) (y : α) :
    MeasurableSet (returns P U k y) := by
  induction k generalizing P with
  | zero =>
    have e : returns P U 0 y = Prod.fst ⁻¹' {ω | P ω [] = .inl y} := by
      ext z
      constructor
      · intro r; cases r with | stop h => exact h
      exact fun h => .stop h
    rw [e]
    exact measurable_fst (m _ _)
  | succ k ih =>
    let E := fun i : W => fun b : Bool =>
      (Prod.fst ⁻¹' {ω | P ω [] = .inr i}) ∩
      (Prod.snd ⁻¹' {x : X | x i = b}) ∩ returns (fun ω => after (P ω) b) U k y
    have e : returns P U (k+1) y = ⋃ i ∈ U, ⋃ b, E i b := by
      ext z
      constructor
      · intro r
        cases r with
        | @read _ i _ _ p h s =>
          exact Set.mem_iUnion₂.mpr ⟨i,h,Set.mem_iUnion.mpr ⟨z.2 i,⟨p,rfl⟩,s⟩⟩
      intro r
      obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp r
      obtain ⟨b,⟨p,v⟩,t⟩ := Set.mem_iUnion.mp h
      exact .read p hi (by rw [show z.2 i = b from v]; exact t)
    rw [e]
    refine MeasurableSet.biUnion (Set.to_countable U) fun i _ => MeasurableSet.iUnion fun b => ?_
    exact ((measurable_fst (m [] (.inr i))).inter
      (measurable_snd ((measurable_pi_apply i) (measurableSet_singleton b)))).inter
        (ih (fun t z => m (b::t) z))

def finished (P : Ω → Strategy α) (z : Ω × X) := ∃ k y, z ∈ returns P Set.univ k y

theorem measurable_exceeds (m : Chooses P) (q : ℕ) : MeasurableSet (exceeds P q) := by
  have e : exceeds P q = ⋃ k ∈ Set.Ioi q, ⋃ y, returns P Set.univ k y := by
    ext z
    simp [exceeds,returns,and_comm]
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
    MeasurableSet.iUnion (measurable_returns m _ k)

theorem measurable_leaves (m : Chooses P) (U : Set W) : MeasurableSet (leaves P U) := by
  have e : leaves P U = ⋃ k, ⋃ y, (returns P Set.univ k y \ returns P U k y) := by
    ext z
    simp [leaves,returns]
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun y =>
    (measurable_returns m _ k y).diff (measurable_returns m _ k y)

end LampQueries.Random
