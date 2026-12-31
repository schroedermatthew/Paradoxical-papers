import Paper6.Stages
import Paper6.Simultaneous
import Paper5.ChargeAuxiliary
import Paper5.ColorMinimal

/-! # From a row diagram to simultaneous models (§§7–8 and §1.2)
The hypotheses separate the required construction from the conclusions.
In particular the period calculation assumes only the finite tests and
the individual row equations. -/

namespace Paper6
open Set Function Paper1 Paper5 TopologicalSpace
variable {Γ R Y : Type} [Group Γ] [TopologicalSpace R] [MulAction Γ R]
  [TopologicalSpace Y] [MulAction Γ Y] [MulAction.IsMinimal Γ Y]

theorem factor_minimal (f : C(Y,R)) (onto : Surjective f)
    (eqv : ∀ (g : Γ) y, f (g • y) = g • f y) : MulAction.IsMinimal Γ R := by
  constructor
  intro x
  obtain ⟨y,rfl⟩ := onto x
  apply (onto.denseRange.dense_image f.continuous (MulAction.dense_orbit Γ y)).mono
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  exact ⟨g,(eqv g y).symm⟩

omit [MulAction.IsMinimal Γ Y] in
theorem factor_free (free : IsFreeAction Γ R) (p : C(Y,R))
    (eqv : ∀ (g : Γ) y, p (g • y) = g • p y) : IsFreeAction Γ Y :=
  fun g x h => free g (p x) ((eqv g x).symm.trans (congrArg p h))

namespace Diagram
variable {X : Rows → Type} [∀ J, TopologicalSpace (X J)] [∀ J, MulAction Γ (X J)]
  [∀ J, ContinuousConstSMul Γ (X J)] (P : Diagram Y X)
  [CompactSpace Y] [∀ J, CompactSpace (X J)] [∀ J, MetrizableSpace (X J)]
  [∀ J, ZeroDimensionalSpace (X J)] [∀ J, MeasurableSpace (X J)] [∀ J, BorelSpace (X J)]

/-- §1.2 and §§7–8. Conditional reduction of Theorem A, using the common
factor and completion data and the finite tests of the two cases. -/
theorem simultaneous_of_rows [Infinite Γ] [T2Space R] [ContinuousConstSMul Γ R]
    (he : ∀ J (g : Γ) y, P.q J (g • y) = g • P.q J y)
    (row : ∀ J : Rows, ∀ k ∈ J, period Γ (X J) ∣ k.val)
    (test : ∀ F : Finset ℕ+, rowGcd F ∣ period Γ (X F))
    (free : IsFreeAction Γ R) (none : ¬HasInvariantProbability Γ R)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ R)
    (π : ∀ J, C(X J,R)) (onto : ∀ J, Surjective (π J))
    (eqv : ∀ J (g : Γ) x, π J (g • x) = g • π J x)
    (D : Set R) (ne : D.Nonempty) (gd : IsGδ D) (inv : ∀ (g : Γ) r, r ∈ D → g • r ∈ D)
    (single : ∀ J x y, π J x ∈ D → π J x = π J y → x = y)
    (iso : ∀ J, ∃ e : X ∅ ≃ᵐ X J, (∀ (g : Γ) x, e (g • x) = g • e x) ∧
      ∀ x, π J (e x) = π ∅ x) : Simultaneous Γ := by
  let _ : ∀ J, MulAction.IsMinimal Γ (X J) := fun J =>
    factor_minimal (P.q J) (P.onto J) (he J)
  have hf (J) := factor_free free (π J) (eqv J)
  let _ : ∀ J, IsCantor (X J) := fun J => by
    obtain ⟨r,_⟩ := ne
    let _ : Nonempty (X J) := ⟨(onto J r).choose⟩
    exact StageLimit.cantor_of_free_minimal (Γ := Γ) (hf J)
  exact theoremA_of_models hf (P.period_of_finite_tests he row test)
    (fun J h => none (h.push (π J) (eqv J)))
    (fun e J => (amen e).lift (π J) (eqv J)) π onto eqv D ne gd inv single iso

end Diagram
end Paper6
