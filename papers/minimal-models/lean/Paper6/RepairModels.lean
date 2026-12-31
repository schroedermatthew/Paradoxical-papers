import Paper6.RepairPairs
import Paper6.InsertActualTest
import Paper6.BoardModels

/-! # A single radius for all inserted rows, and Case I (§9.4) -/

noncomputable section
namespace Paper6.Repair.Data
open Classical Finset Paper1 Paper5 TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open Flow Flow.Graph Board MarkSetup

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
  (a : Data Γ B) (hf : IsFreeAction Γ B)
  {J K : ℕ → Shape Γ} {E U : ℕ → Set B} {w v : ℕ → a.rules.space}
  {n k p : ℕ} {d : ℕ+} {t : ℕ → Test Γ B}

/-- The relevant pairs consist of a family and a positive divisor
of its height. Use the same finite maximum for every test domain. -/
theorem thresholds {n : ℕ} (Q : ℕ → ℕ+ → ℕ → Prop)
    (h : ∀ k < n, ∀ d : ℕ+, d.val ∣ k+1 → ∃ r, ∀ s ≥ r, Q k d s) :
    ∃ s, ∀ k < n, ∀ d : ℕ+, d.val ∣ k+1 → Q k d s := by
  let I := Σ k : Fin n, ↥((k.val+1).divisors)
  have dvd (j : I) := (Nat.mem_divisors.mp j.2.property).1
  let d (j : I) : ℕ+ := ⟨j.2.val,Nat.pos_of_dvd_of_pos (dvd j) (Nat.succ_pos _)⟩
  choose r bound using fun j : I => h _ j.1.isLt (d j) (dvd j)
  refine ⟨univ.sup r,?_⟩
  intro k hk e he
  let j : I := ⟨⟨k,hk⟩,⟨e.val,Nat.mem_divisors.mpr ⟨he,Nat.succ_ne_zero _⟩⟩⟩
  exact bound j _ (le_sup (f := r) (mem_univ _))

variable [Countable Γ]

/-- Simultaneous induction on the data of §§6 and 9. -/
theorem extra (t : ℕ → Test Γ B) : a.setup.Extra t (a.Stage hf) where
  zero := fun _ _ _ k hk => (Nat.not_lt_zero k hk).elim
  transfer := fun e f g h => a.transfer hf e f g h
  step := by
    intro J E w n hist st
    let Q := fun k d s => a.Ready (widen J n s) w
      (a.old hf (widen J n s) E (n+1)) (n+1) k d
    obtain ⟨s,hs⟩ := thresholds (n := n+1) Q fun _ hk _ hd =>
      a.one_pair hf hist (a.at_step hf st hk hd)
    exact ⟨_,widen_old J n s,hist.widen s,hs⟩

variable [Infinite Γ] [MetrizableSpace B] [Nonempty B] [MulAction.IsMinimal Γ B]

include a hf in
theorem assembled (none : ¬HasInvariantProbability Γ B)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ B)
    (inf : period Γ B = 0) : FamilyModels Γ ∧ Simultaneous Γ := by
  let _ : Nonempty a.rules.space := a.nonempty
  refine build_extra hf none amen inf a.transport a.moves a.fill
    (a.A.periodI a.one.symm a.H a.inc a.stay a.init.C) (a.Stage hf) (a.extra hf) ?_
  intro J E w t n X hist ready stage I ne hi
  exact a.test19 hf hist ready stage I ne hi

include hf in
theorem caseI {H : Subgroup Γ} {S : Finset Γ} (common : Base.CommonSteps H S)
    (noH : ¬HasInvariantProbability H B) (none : ¬HasInvariantProbability Γ B)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ B)
    (inf : period Γ B = 0) (hp : Base.Preserves Γ B) :
    FamilyModels Γ ∧ Simultaneous Γ := by
  let _ : ContinuousConstSMul H B := ⟨fun g => continuous_const_smul g.val⟩
  obtain ⟨p⟩ := data common noH hp
  exact p.assembled hf none amen inf

end Paper6.Repair.Data
