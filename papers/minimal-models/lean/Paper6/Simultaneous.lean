import Paper6.UniqueLifts
import Paper5.AmenableComparison
import Paper1.Cantor

/-! # Why Theorem A follows from the models of Theorem B (§1.2)
The common Borel space is the empty-row model. The homeomorphisms in the
conclusion record the topology induced on the same invariant subset. -/
namespace Paper6
open Set Function Paper5 Paper1

def Simultaneous (Γ : Type) [Group Γ] : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : IsCantor W)
    (_ : MeasurableSpace W) (_ : BorelSpace W) (_ : MulAction Γ W)
    (_ : ContinuousConstSMul Γ W) (E : Set W),
    IsFreeAction Γ W ∧ Dense E ∧ IsGδ E ∧ (∀ (g : Γ) w, w ∈ E → g • w ∈ E) ∧
    ∀ d : ℕ, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (_ : MulAction Γ Z)
      (_ : ContinuousConstSMul Γ Z) (e : W ≃ᵐ Z) (V : Set Z),
      IsFreeAction Γ Z ∧ MulAction.IsMinimal Γ Z ∧ period Γ Z = d ∧
      ¬HasInvariantProbability Γ Z ∧ (∀ (g : Γ) w, e (g • w) = g • e w) ∧
      Dense V ∧ IsGδ V ∧ e ⁻¹' V = E ∧ (∃ h : E ≃ₜ V, ∀ w : E, (h w).val = e w.val) ∧
      (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ Z ∧
        ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (Equidecomp Γ Z i j ↔ (d : ℤ) ∣ (j : ℤ) - i))

/-- Theorem A from the data of B(a,b). Neither the universal mapping property
nor any uniformity of the Borel identifications in J is needed. -/
theorem theoremA_of_models {Γ R : Type} [Group Γ] [TopologicalSpace R] [T2Space R]
    [MulAction Γ R] {X : Rows → Type} [∀ J, TopologicalSpace (X J)]
    [∀ J, IsCantor (X J)] [∀ J, MeasurableSpace (X J)] [∀ J, BorelSpace (X J)]
    [∀ J, MulAction Γ (X J)] [∀ J, ContinuousConstSMul Γ (X J)]
    [∀ J, MulAction.IsMinimal Γ (X J)]
    (free : ∀ J, IsFreeAction Γ (X J))
    (per : ∀ J, period Γ (X J) = rowGcd J)
    (none : ∀ J, ¬ HasInvariantProbability Γ (X J))
    (amen : ExactGroup.{0,0} Γ → ∀ J, TopologicallyAmenable Γ (X J))
    (π : ∀ J, C(X J,R)) (onto : ∀ J, Surjective (π J))
    (eqv : ∀ J (g : Γ) x, π J (g • x) = g • π J x)
    (D : Set R) (ne : D.Nonempty) (gd : IsGδ D) (inv : ∀ (g : Γ) r, r ∈ D → g • r ∈ D)
    (single : ∀ J x y, π J x ∈ D → π J x = π J y → x = y)
    (iso : ∀ J, ∃ e : X ∅ ≃ᵐ X J, (∀ (g : Γ) x, e (g • x) = g • e x) ∧
      ∀ x, π J (e x) = π ∅ x) : Simultaneous Γ := by
  let V (J) := π J ⁻¹' D
  have dense (J) : Dense (V J) := dense_lifts ne inv _ (onto J) (eqv J)
  let link (J) : V J ≃ₜ D := uniqueHomeo (π J) (onto J) (single J)
  refine ⟨X ∅,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    V ∅,free _,dense _,gd.preimage (π ∅).continuous,?_,?_⟩
  · intro g x hx
    change π ∅ (g • x) ∈ D
    rw [eqv]
    exact inv _ _ hx
  intro d
  let J := periodRows d
  have pd : period Γ (X J) = d := (per J).trans (periodRows_gcd d)
  obtain ⟨e,he,b⟩ := iso J
  refine ⟨X J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    e,V J,free _,inferInstance,pd,none _,he,dense _,gd.preimage (π J).continuous,?_,?_,?_⟩
  · ext x
    change π J (e x) ∈ D ↔ π ∅ x ∈ D
    rw [b]
  · refine ⟨(link ∅).trans (link J).symm,fun x => ?_⟩
    let y : V J := ⟨e x.val, show π J (e x.val) ∈ D by rw [b]; exact x.property⟩
    have eq : link J y = link ∅ x := Subtype.ext (b _)
    exact congrArg Subtype.val ((link J).symm_apply_eq.mpr eq.symm)
  · intro exactΓ
    refine ⟨amen exactΓ J,fun i j hi hj => ?_⟩
    rw [(amen exactΓ J).equidecomp_iff hi hj,pd]

end Paper6
