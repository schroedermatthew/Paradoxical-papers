import SubexponentialRanks.Entrance

/-! # §4. Construct disjoint Borel marks and the positive tag of each marked point -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Marking
variable {X : Type} [MeasurableSpace X] {R : X → X → Prop}
    {w : X → ℕ} {L : ℕ → ℕ} {ε : ℕ → ℝ}

theorem tags (b : Measurable (Y R w)) (T : ∀ i, Stage R w i (L i) (ε i))
    {g : X → ℕ} (m : Measurable g) (inside : ∀ i x, Y R w x → g x ≤ i+1 → x ∈ D R w i) :
    ∃ t : X → ℕ, Measurable t ∧ (∀ i x, t x = i+1 → g x ≤ i+1) ∧
    (∀ i x, Y R w x → g x ≤ i+1 → free t i x →
      ∃ j, j ≤ Orbit.J (i+1) (L i) ∧ t ((T i).P^[j] x) = i+1) ∧
    ∀ i x n, number (fun y => t y = i+1) (fun j => (T i).P^[j] x) n ≤ (n:ℝ)/(L i : ℝ) + 2 := by
  let B := {p : X → Prop // Measurable p}
  let S (i : ℕ) (u : B) (x : X) := Y R w x ∧ g x ≤ i+1 ∧ u.val x
  have ex (i : ℕ) (u : B) := (T i).mark (S i u)
    (b.and ((measurableSet_le m measurable_const).mem.and u.prop))
    (fun x h => inside i x h.1 h.2.1)
  choose next mn sub hit bound using ex
  let U : ℕ → B := Nat.rec ⟨fun _ => True,measurable_const⟩
    (fun i u => ⟨fun x => u.val x ∧ ¬ next i u x,u.prop.and (mn i u).not⟩)
  let M (i : ℕ) := next i (U i)
  have eq (i : ℕ) (x : X) : (U i).val x ↔ ∀ j, j < i → ¬ M j x := by
    induction i with
    | zero => exact ⟨fun _ j h => by omega,fun _ => trivial⟩
    | succ i ih =>
      change (U i).val x ∧ ¬ M i x ↔ _
      rw [ih]
      constructor
      · intro h j l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with k|rfl
        · exact h.1 _ k
        · exact h.2
      exact fun h => ⟨fun j k => h j (by omega),h i (by omega)⟩
  have unique (x i j) (a : M i x) (c : M j x) : i = j := by
    have e := (eq i x).mp (sub i (U i) x a).2.2
    have f := (eq j x).mp (sub j (U j) x c).2.2
    exact le_antisymm (le_of_not_gt fun l => e j l c) (le_of_not_gt fun l => f i l a)
  let ok (x : X) (n : ℕ) := ∀ j, M j x ↔ n = j+1
  have exist (x) : ∃ n, ok x n := by
    by_cases a : ∃ i, M i x
    · obtain ⟨i,h⟩ := a
      exact ⟨i+1,fun j => ⟨fun k => congrArg Nat.succ (unique x i j h k),
        fun e => by rwa [← Nat.succ.inj e]⟩⟩
    exact ⟨0,fun j => ⟨fun h => (a ⟨j,h⟩).elim,by omega⟩⟩
  let t (x) := Nat.find (exist x)
  have tag (i x) : M i x ↔ t x = i+1 := Nat.find_spec (exist x) i
  have test (n) : MeasurableSet {x | ok x n} := by
    simp only [ok,iff_iff_implies_and_implies]
    exact (Measurable.forall fun i => ((mn i (U i)).imp measurable_const).and
      (measurable_const.imp (mn i (U i)))).setOf
  refine ⟨t,measurable_find exist test,fun i x h => (sub i (U i) x ((tag i x).mpr h)).2.1,?_,?_⟩
  · intro i x h l f
    have a : (U i).val x := by
      apply (eq i x).mpr
      intro j hj n
      have := (tag _ _).mp n
      unfold free at f
      omega
    obtain ⟨j,k,r⟩ := hit i (U i) x ⟨h,l,a⟩
    exact ⟨j,k,(tag _ _).mp r⟩
  intro i x n
  rw [show (fun y => t y = i+1) = M i by funext y; exact propext (tag _ _).symm]
  exact bound i (U i) x n

end Marking
end SubexponentialRanks
