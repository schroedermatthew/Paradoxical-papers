import Paper6.Common
import Paper6.Assembly

/-! # Passage from the marked stages to Theorems B and A
This is a conditional theorem. The concrete marked stages, the legal
flow projections, the encoding maps and the period tests must be supplied.
Minimality of the full model and the common locus of unique lifts are derived. -/

namespace Paper6.MarkStages
open Set Topology TopologicalSpace Function Paper5 Paper1
open Paper5.Reduction Paper5.Reduction.Shapes
variable {Γ B W Z : Type} [Group Γ] [Infinite Γ] [Countable Γ]
  [TopologicalSpace B] [ZeroDimensionalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] [MulAction.IsMinimal Γ B]
  [TopologicalSpace W] [T0Space W] [MulAction Γ W]
  {S : Finset Γ} {D : Proper S} {J : ℕ → Shape Γ} {E : ℕ → Set B}
  {R : Readings Γ B W} {Y : ℕ → SubMulAction Γ W} {X : SubMulAction Γ W}
  {t : ℕ → Test Γ B} [Nonempty X] [CompactSpace X]
  [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] [ZeroDimensionalSpace Z]
  [MulAction Γ Z] [ContinuousConstSMul Γ Z]
  {L : Rows → Type} [∀ I, TopologicalSpace (L I)] [∀ I, CompactSpace (L I)]
  [∀ I, MetrizableSpace (L I)] [∀ I, ZeroDimensionalSpace (L I)]
  [∀ I, MeasurableSpace (L I)] [∀ I, BorelSpace (L I)]
  [∀ I, MulAction Γ (L I)] [∀ I, ContinuousConstSMul Γ (L I)]

/-- §§6–10. Apply the marker recurrence, singleton-locus proof, Borel
Schröder–Bernstein and the row reduction to the same diagram. -/
theorem models (s : MarkStages D J E R Y t) (lim : (X : Set W) = ⋂ n, (Y n : Set W))
    (obs : IsInducing R.record)
    (shift : ∀ (g : Γ) w k v, R.row (g⁻¹ • w) k v = R.row w k (g*v))
    (free : IsFreeAction Γ B) (none : ¬HasInvariantProbability Γ B)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ B)
    (b : C(Z,B)) (eb : ∀ (g : Γ) z, b (g • z) = g • b z)
    (p : C(X,Z)) (onto : Surjective p) (ep : ∀ (g : Γ) x, p (g • x) = g • p x)
    (forget : ∀ x, b (p x) = R.base x.val)
    (M : Z → ℕ → Set Γ) (marks : ∀ x : X, M (p x) = R.mark x.val)
    (op : ∀ i g, IsOpen {z | g ∈ M z i})
    (eqv : ∀ (g : Γ) z i v, v ∈ M (g • z) i ↔ g⁻¹*v ∈ M z i)
    (P : Diagram X L) (π : ∀ I, C(L I,Z))
    (he : ∀ I (g : Γ) x, P.q I (g • x) = g • P.q I x)
    (base : ∀ I x, π I (P.q I x) = p x)
    (varies : P.VariableRows) (splice : P.CanSplice)
    (coding : ∀ I, ∃ (u : L ∅ → L I) (w : L I → L ∅),
      Measurable u ∧ Measurable w ∧ Injective u ∧ Injective w ∧
      (∀ (g : Γ) x, u (g • x) = g • u x) ∧ (∀ (g : Γ) x, w (g • x) = g • w x) ∧
      (∀ x, π I (u x) = π ∅ x) ∧ ∀ x, π ∅ (w x) = π I x)
    (row : ∀ I : Rows, ∀ k ∈ I, period Γ (L I) ∣ k.val)
    (test : ∀ F : Finset ℕ+, rowGcd F ∣ period Γ (L F)) :
    P.Realizes π Γ ∧ Simultaneous Γ := by
  let _ : MulAction.IsMinimal Γ X := s.minimal lim obs
  have same (x y) (e : p x = p y) : R.base x.val = R.base y.val := by rw [← forget,← forget,e]
  obtain ⟨each,_,_,inv,unique⟩ := s.common_locus lim shift obs p onto M marks op eqv same
  refine P.theoremB_of_diagram π he p base onto ep (factor_free free b eb)
    (fun h => none (h.push b eb)) (fun ex => (amen ex).lift b eb) row test ?_
    (protectedSites J M) (fun i => (each i).1) (fun i => (each i).2) inv unique varies splice
  intro I
  let _ : Nonempty (L I) := Nonempty.map (P.q I) inferInstance
  obtain ⟨u,w,mu,mw,iu,iw,eu,ew,pu,pw⟩ := coding I
  let _ : ∀ J, StandardBorelSpace (L J) := fun J => by
    let _ := metrizableSpaceMetric (L J)
    infer_instance
  exact borel_over (π ∅) (π I) u w mu mw iu iw eu ew pu pw

end Paper6.MarkStages
