import Paper5.BoundaryFamily
import Paper5.BoundaryPeriodOne
import Paper5.ChargeExact

/-! # Amenable models for exact groups

The integer charge of the extra factor preserves each period and
projection preserves amenability. A product of Borel isomorphisms
keeps the same common Borel action. In period one we may also pass
to a minimal closed subsystem.
-/

noncomputable section
namespace Paper5
open TopologicalSpace Paper1

variable {Γ : Type} [Group Γ] [Countable Γ]

theorem PeriodOne.theoremD_one_exact (hg : ¬IsAmenable Γ) (he : ExactGroup.{0,0} Γ) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
        (_ : MulAction Γ Z) (_ : ContinuousConstSMul Γ Z),
      IsFreeAction Γ Z ∧ MulAction.IsMinimal Γ Z ∧ period Γ Z = 1 ∧ TopologicallyAmenable Γ Z := by
  classical
  obtain ⟨X,_,_,_,_,hx,_,hp⟩ := theoremD_one hg
  obtain ⟨Y,_,_,_,_,_,_,_,⟨μ⟩,ha⟩ := exact_charge Γ he
  have : Infinite Γ := by
    by_contra! h
    let _ := Fintype.ofFinite Γ
    obtain ⟨_, _, _, ex⟩ := exists_symmetric_expansion hg 2
    have h₁ := (ex Finset.univ).trans (Finset.card_le_univ _)
    rw [Finset.card_univ] at h₁
    have h₂ : 0 < Fintype.card Γ := Fintype.card_pos
    omega
  have free : IsFreeAction Γ (X × Y) := fun g z e => hx g z.1 (congrArg Prod.fst e)
  obtain ⟨M,_,hM,hf,hm,eq⟩ := minimize free ((μ.period_prod (X := X)).trans hp)
  refine ⟨M,inferInstance,hM,inferInstance,inferInstance,hf,hm,eq,?_⟩
  exact ha.lift ⟨fun z : M => z.val.2,continuous_snd.comp continuous_subtypeVal⟩ (fun _ _ => rfl)

/-- The common models of B with the additional geometric conclusions of C. -/
def Simultaneous (Γ : Type) [Group Γ] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X) (_ : MeasurableSpace X)
    (_ : BorelSpace X) (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
    Scale.conclusions Γ X ∧ period Γ X = 0 ∧ (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ X) ∧
    ∀ k : ℕ, 0 < k → ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (_ : MulAction Γ Z) (_ : ContinuousConstSMul Γ Z),
      Scale.conclusions Γ Z ∧ period Γ Z = k ∧ (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ Z) ∧
      ∃ e : X ≃ᵐ Z, ∀ (g : Γ) z, e (g • z) = g • e z

theorem extra :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : Nonempty V) (_ : CompactSpace V)
      (_ : MetrizableSpace V) (_ : ZeroDimensionalSpace V)
      (_ : MulAction Γ V) (_ : ContinuousConstSMul Γ V),
      Nonempty (Charge Γ V ℤ) ∧ (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ V) := by
  by_cases h : ExactGroup.{0,0} Γ
  · obtain ⟨V,t,n,c,m,z,a,s,q,e⟩ := exact_charge Γ h
    exact ⟨V,t,n,c,m,z,a,s,q,fun _ => e⟩
  · let _ : MulAction Γ Unit := { smul := fun _ x => x, one_smul := fun _ => rfl,
                                  mul_smul := fun _ _ _ => rfl }
    let _ : ContinuousConstSMul Γ Unit := ⟨fun _ => continuous_id⟩
    exact ⟨Unit,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,⟨Charge.fixedPoint () (fun _ => rfl)⟩,fun e => (h e).elim⟩

namespace Scale
attribute [local instance] shift shiftSmul shiftCont
variable {φ : Base →* Γ} {hφ : Function.Injective φ}

/-- Theorem B for groups covered by the simultaneous construction
of Theorem C, including the exact-group conclusion. -/
theorem Realizes.simultaneous (h : Realizes φ hφ) : Simultaneous Γ := by
  obtain ⟨Y,_,_,_,_,_,_,h₀,hp,hs⟩ := h
  obtain ⟨V,_,_,_,_,_,_,_,⟨μ⟩,ha⟩ := extra (Γ := Γ)
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let X := common φ hφ Y
  have : IsCantor X := h₀.1
  have : IsCantor (X × V) := cantor_times_compact
  have hX : conclusions Γ (X × V) :=
    conclusions_of_map φ (fun g z e => h₀.2.1 g _ (congrArg Prod.fst e))
      ⟨fun z => evaluate z.1.1.1, continuous_evaluate.comp
        (continuous_fst.comp (continuous_fst.comp continuous_fst))⟩
      (fun g z => eval_equivariant g z.1.1.1)
  refine ⟨X × V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hX,
    (μ.period_prod (X := X)).trans hp,
    fun h => (ha h).lift ⟨Prod.snd,continuous_snd⟩ (fun _ _ => rfl),?_⟩
  rintro (_ | n) hn
  · omega
  obtain ⟨hz,he,iso,eqv⟩ := hs n
  let Z := X × endFactor φ hφ n
  have : IsCantor Z := hz.1
  have : IsCantor (Z × V) := cantor_times_compact
  have hZ : conclusions Γ (Z × V) :=
    conclusions_of_map φ (fun g z e => hz.2.1 g _ (congrArg Prod.fst e))
      ⟨fun z => evaluate z.1.1.1.1, continuous_evaluate.comp
        (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))⟩
      (fun g z => eval_equivariant g z.1.1.1.1)
  refine ⟨Z × V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hZ,
    (μ.period_prod (X := Z)).trans he,
    fun h => (ha h).lift ⟨Prod.snd,continuous_snd⟩ (fun _ _ => rfl),
    iso.prodCongr (MeasurableEquiv.refl V),fun g z => ?_⟩
  exact Prod.ext (eqv g z.1) rfl

theorem theoremB_subgroup [IsMulTorsionFree Γ] (φ : Base →* Γ) (hφ : Function.Injective φ) :
    Simultaneous Γ := (theoremC_torsionFree φ hφ).simultaneous

end Scale
end Paper5
