import Paper6.MarkActualStep

/-! # From legal completions to the compact minimal model, §§5–6 -/

noncomputable section
namespace Paper6
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [MulAction Γ B] [MulAction Γ W]
  [TopologicalSpace B] [TopologicalSpace W] {S : Finset Γ}
  {D : Proper S} {R : Readings Γ B W}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m : ℕ}

namespace MarkSetup
variable {P : MarkSetup D R} {w z : ℕ → W} {t : ℕ → Test Γ B}

/-- Conditions (E2), (E4) and the copied pattern imply the complete
center test, including every row slot with source in the new shape. -/
theorem Entry.center {T : Test Γ B} (h : P.Entry J E w T n)
    {y : W} (hy : y ∈ P.pattern J E w n) :
    AtCenter R J (Test.chosen R T n (P.stage J E w n)) n (w n) y :=
  ⟨(h.subset hy.1).2,P.rows _ _ _ _ hy.2 (h.subset hy.1).1⟩

variable [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B] [MulAction.IsMinimal Γ B]
  [CompactSpace W] [ContinuousConstSMul Γ W]

/-- Each installed pattern is closed, and a point satisfying it matches
the witness in every coordinate needed by the scheduled test. -/
theorem limit (H : ∀ n, P.History J E w t n) (rep : Test.Repeats t)
    (eb : ∀ (g : Γ) y, R.base (g • y) = g • R.base y)
    (em : ∀ (g : Γ) y i v, v ∈ R.mark (g • y) i ↔ g⁻¹*v ∈ R.mark y i)
    (cm : ∀ i v, IsClopen {y | v ∈ R.mark y i}) (obs : IsInducing R.record) :
    ∃ (Y : ℕ → SubMulAction Γ W) (X : SubMulAction Γ W),
      (∀ n, (Y n : Set W) = P.stage J E w n) ∧
      (∀ n, IsClosed (Y n : Set W)) ∧ (∀ n, (Y (n+1) : Set W) ⊆ Y n) ∧
      MarkStages D J E R Y t ∧ (X : Set W) = ⋂ n, (Y n : Set W) ∧
      IsClosed (X : Set W) ∧ (X : Set W).Nonempty ∧ MulAction.IsMinimal Γ X := by
  refine mark_limit (A := P.pattern J E w) eb em cm obs (fun i => (H i).data) ?_ rep ?_
  · intro i
    exact (((H (i+1)).data.clopen i (Nat.lt_succ_self i)).isClosed.preimage
      obs.continuous.fst).inter (P.closed _ _ _)
  · intro i
    have h := (H (i+1)).entry i (Nat.lt_succ_self i)
    exact ⟨w i,h.mem,h.witness,fun _ hy => h.center hy⟩

/-- Start with the empty marking. At every stage choose a witness from
the actual preceding locus. The result retains a full compatible history
for later arguments about protected sites, incident edges and legal rows. -/
theorem construct [Countable Γ] [SecondCountableTopology B]
    [CompactSpace B] [T2Space B] [Nonempty B] [Nonempty W]
    (P : MarkSetup D R) (hf : Paper1.IsFreeAction Γ B) (complete : P.Completes)
    (eb : ∀ (g : Γ) y, R.base (g • y) = g • R.base y)
    (em : ∀ (g : Γ) y i v, v ∈ R.mark (g • y) i ↔ g⁻¹*v ∈ R.mark y i)
    (cm : ∀ i v, IsClopen {y | v ∈ R.mark y i}) (obs : IsInducing R.record) :
    ∃ (J : ℕ → Shape Γ) (E : ℕ → Set B) (w : ℕ → W) (t : ℕ → Test Γ B)
      (Y : ℕ → SubMulAction Γ W) (X : SubMulAction Γ W),
      (∀ n, P.History J E w t n) ∧ (∀ n, (Y n : Set W) = P.stage J E w n) ∧
      (∀ n, IsClosed (Y n : Set W)) ∧ (∀ n, (Y (n+1) : Set W) ⊆ Y n) ∧
      MarkStages D J E R Y t ∧ (X : Set W) = ⋂ n, (Y n : Set W) ∧
      IsClosed (X : Set W) ∧ (X : Set W).Nonempty ∧ MulAction.IsMinimal Γ X := by
  obtain ⟨t,rep⟩ := Test.schedule (Γ := Γ) (B := B)
  obtain ⟨J,E,w,H⟩ := P.histories t hf complete eb
  obtain ⟨Y,X,h⟩ := limit H rep eb em cm obs
  exact ⟨J,E,w,t,Y,X,H,h⟩

end MarkSetup
end Paper6
