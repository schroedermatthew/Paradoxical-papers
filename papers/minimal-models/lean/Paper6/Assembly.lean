import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Connected.Separation
import Paper6.Models
import Paper6.Borel

/-! # Assembling the conclusions for one family of projections (§§1, 7–8)
The data of a compact row construction are hypotheses here. These include
the finite obstructions, independent legal choices and Borel
identifications on the entire spaces. -/

namespace Paper6
open Function Set Paper1 Paper5 TopologicalSpace

variable {Γ Y R : Type} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
  [TopologicalSpace R] [MulAction Γ R] [ContinuousConstSMul Γ R]
  {X : Rows → Type} [∀ I, TopologicalSpace (X I)] [∀ I, MulAction Γ (X I)]
  [∀ I, ContinuousConstSMul Γ (X I)] [∀ I, MeasurableSpace (X I)]

omit [MulAction Γ R] [ContinuousConstSMul Γ R] [∀ I, ContinuousConstSMul Γ (X I)] in
/-- §7.3. Composing the identifications with the empty model keeps the
marked factor fixed on every point. -/
theorem pairwise_over (π : ∀ I, C(X I,R))
    (iso : ∀ J, ∃ e : X ∅ ≃ᵐ X J, (∀ (g : Γ) x, e (g • x) = g • e x) ∧
      ∀ x, π J (e x) = π ∅ x) (I J : Rows) :
    ∃ e : X I ≃ᵐ X J, (∀ (g : Γ) x, e (g • x) = g • e x) ∧ ∀ x, π J (e x) = π I x := by
  obtain ⟨a,ea,pa⟩ := iso I
  obtain ⟨b,eb,pb⟩ := iso J
  refine ⟨a.symm.trans b,?_,?_⟩
  · intro g x
    obtain ⟨y,rfl⟩ := a.surjective x
    change b (a.symm (g • a y)) = g • b (a.symm (a y))
    rw [← ea,a.symm_apply_apply,a.symm_apply_apply,eb]
  · intro x
    obtain ⟨y,rfl⟩ := a.surjective x
    change π J (b (a.symm (a y))) = π I (a y)
    rw [a.symm_apply_apply,pb,pa]

namespace Diagram
variable [CompactSpace Y] [∀ I, CompactSpace (X I)] [∀ I, MetrizableSpace (X I)]
  [∀ I, ZeroDimensionalSpace (X I)] [∀ I, BorelSpace (X I)]
  [CompactSpace R] [MetrizableSpace R] [ZeroDimensionalSpace R]
  (P : Diagram Y X) (π : ∀ I, C(X I,R))

/-- The conclusions of Theorem B for a specified family. Fiber products use
the intersection projection. Both projections of the homeomorphism are
the deletion maps, so equivariance follows from their equivariance. -/
def Realizes (Γ : Type) [Group Γ] [MulAction Γ R] [ContinuousConstSMul Γ R]
    [∀ I, MulAction Γ (X I)] [∀ I, ContinuousConstSMul Γ (X I)] : Prop :=
  IsCantor R ∧ IsFreeAction Γ R ∧ MulAction.IsMinimal Γ R ∧
  ¬HasInvariantProbability Γ R ∧ (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ R) ∧
  (∀ J, IsCantor (X J) ∧ IsFreeAction Γ (X J) ∧ MulAction.IsMinimal Γ (X J) ∧
    period Γ (X J) = rowGcd J ∧ ¬HasInvariantProbability Γ (X J) ∧
    (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ (X J)) ∧ Surjective (π J) ∧
    ∀ (g : Γ) x, π J (g • x) = g • π J x) ∧
  (∀ I J, ∃ e : X I ≃ᵐ X J, (∀ (g : Γ) x, e (g • x) = g • e x) ∧
    ∀ x, π J (e x) = π I x) ∧
  (∃ D : Set R, Dense D ∧ IsGδ D ∧ (∀ (g : Γ) x, x ∈ D → g • x ∈ D) ∧
    ∀ I, (∀ r ∈ D, ∃! x, π I x = r) ∧
      ∃ e : (π I ⁻¹' D) ≃ₜ D, ∀ x, (e x).val = π I x.val) ∧
  (∀ I J, (∃ f : C(X I,X J), ∀ x, π J (f x) = π I x) ↔ J ⊆ I) ∧
  (∀ I J (h : J ⊆ I), (∀ f : C(X I,X J), (∀ x, π J (f x) = π I x) → f = P.drop h) ∧
    Surjective (P.drop h) ∧ ∀ (g : Γ) x, P.drop h (g • x) = g • P.drop h x) ∧
  ∀ I J, ∃ e : X (I ∪ J) ≃ₜ P.Fiber I J, ∀ x, e x = P.split I J x

/-- Theorems B and A conditional on the compact diagram, row equations,
finite tests, Borel identifications and local protection properties.
The invariant dense set is constructed once and used in every model. -/
theorem theoremB_of_diagram [Infinite Γ] [Nonempty Y] [MulAction.IsMinimal Γ Y]
    (he : ∀ J (g : Γ) y, P.q J (g • y) = g • P.q J y)
    (r : C(Y,R)) (base : ∀ J y, π J (P.q J y) = r y)
    (ontoR : Surjective r) (er : ∀ (g : Γ) y, r (g • y) = g • r y)
    (free : IsFreeAction Γ R) (none : ¬HasInvariantProbability Γ R)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ R)
    (row : ∀ J : Rows, ∀ k ∈ J, period Γ (X J) ∣ k.val)
    (test : ∀ F : Finset ℕ+, rowGcd F ∣ period Γ (X F))
    (iso : ∀ J, ∃ e : X ∅ ≃ᵐ X J, (∀ (g : Γ) x, e (g • x) = g • e x) ∧
      ∀ x, π J (e x) = π ∅ x)
    {T : Type} [Countable T] (U : T → Set R)
    (op : ∀ t, IsOpen (U t)) (d : ∀ t, Dense (U t))
    (inv : ∀ (g : Γ) x, x ∈ ⋂ t, U t → g • x ∈ ⋂ t, U t)
    (fixed : ∀ y z, r y ∈ ⋂ t, U t → r y = r z → y = z)
    (varies : P.VariableRows) (splice : P.CanSplice) :
    P.Realizes π Γ ∧ Simultaneous Γ := by
  let _ : Nonempty R := Nonempty.map r inferInstance
  let _ : MulAction.IsMinimal Γ R := factor_minimal r ontoR er
  let _ : IsCantor R := StageLimit.cantor_of_free_minimal (Γ := Γ) free
  have onto (J) : Surjective (π J) := by
    intro x
    obtain ⟨y,rfl⟩ := ontoR x
    exact ⟨P.q J y,base J y⟩
  have ep (J) (g : Γ) (x) : π J (g • x) = g • π J x := by
    obtain ⟨y,rfl⟩ := P.onto J x
    rw [← he,base,base,er]
  let _ : ∀ J, MulAction.IsMinimal Γ (X J) := fun J =>
    factor_minimal (P.q J) (P.onto J) (he J)
  have hf (J) := factor_free free (π J) (ep J)
  let _ : ∀ J, IsCantor (X J) := fun J => by
    let _ : Nonempty (X J) := Nonempty.map (P.q J) inferInstance
    exact StageLimit.cantor_of_free_minimal (Γ := Γ) (hf J)
  let D := ⋂ t, U t
  obtain ⟨dense,gd⟩ := protected_dense U op d
  have lifts : Dense (r ⁻¹' D) := dense_lifts dense.nonempty inv _ ontoR er
  have single (J) (x y) (hx : π J x ∈ D) (e : π J x = π J y) : x = y := by
    obtain ⟨a,rfl⟩ := P.onto J x
    obtain ⟨b,rfl⟩ := P.onto J y
    rw [base] at hx
    rw [base,base] at e
    exact congrArg (P.q J) (fixed a b hx e)
  have per := P.period_of_finite_tests he row test
  have no (J) (hp : HasInvariantProbability Γ (X J)) := none (hp.push _ (ep J))
  have am (ex : ExactGroup.{0,0} Γ) (J) := (amen ex).lift _ (ep J)
  refine ⟨?_,theoremA_of_models hf per no am π onto ep D dense.nonempty gd inv single iso⟩
  let maps : ∀ I, X I → R := fun I => π I
  refine ⟨inferInstance,free,inferInstance,none,amen,fun J =>
    ⟨inferInstance,hf J,inferInstance,per J,no J,fun e => am e J,onto J,ep J⟩,
    pairwise_over π iso,⟨D,dense,gd,inv,?_⟩,P.map_iff maps r base lifts single varies,
    fun I J h => ⟨P.map_unique maps r base lifts single h,P.drop_onto h,
      P.drop_equivariant he h⟩,fun I J => ⟨P.fiberHomeo splice I J,fun _ => rfl⟩⟩
  intro J
  refine ⟨fun x hx => ?_,uniqueHomeo (π J) (onto J) (single J),fun _ => rfl⟩
  obtain ⟨a,rfl⟩ := onto J x
  exact ⟨a,rfl,fun b hb => (single J a b hx hb.symm).symm⟩

end Diagram
end Paper6
