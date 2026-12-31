import Paper5.BoundaryFamily
import Paper5.FixedGroveHome
import Paper5.ForestRelations

/-!
# Theorem C, §9.2. The common family and its periods

For finite period take the fixed forest of the embedded free subgroup
over the integrally charged factors. Its choice of ends gives exactly
the remaining boundary coordinate. Proposition 8 then supplies the
lower bound in the presence of the mixing torsion factor.
-/

noncomputable section
namespace Paper5.Fixed
open Paper4 Scale TopologicalSpace
open scoped Grove

attribute [local instance] shift shiftSmul shiftCont

variable {Γ : Type} [Group Γ] (φ : Base →* Γ) (hφ : Function.Injective φ)

/-- Theorem C(a). The boundary decomposition gives the upper bound,
and the coset forest has type `n + 1`. -/
theorem finite_period [Countable Γ] {V Y : Type} [TopologicalSpace V] [Paper1.IsCantor V]
    [MulAction Γ V] [ContinuousConstSMul Γ V] [TopologicalSpace Y] [Nonempty Y]
    [CompactSpace Y] [MetrizableSpace Y] [TotallyDisconnectedSpace Y]
    [MulAction Γ Y] [ContinuousConstSMul Γ Y] (ν : Charge Γ V ℤ)
    (hm : Mixing Γ Y) (hy : period Γ Y = 0)
    (hfree : ∀ g : Γ, IsOfFinOrder g → ∀ y : Y, g • y = y → g = 1) (n : ℕ) :
    period Γ (common φ hφ (V × Y) × endFactor φ hφ n) = n + 1 := by
  let X := (compactFactor φ hφ × V) × (Γ → V × Y)
  let Z := common φ hφ (V × Y) × endFactor φ hφ n
  let ρ := φ.comp (inclusion n)
  have hρ : Function.Injective ρ := hφ.comp (inclusion_injective n)
  let F := FixedGrove.forest ρ hρ X
  have ht : F.TypeK ((n + 1 : ℕ) : ℤ) := by
    have e : (Fintype.card (Basis n) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by
      simp [Basis]
      omega
    rw [←e]
    exact FixedGrove.typeK ρ hρ X
  obtain ⟨ξ⟩ := compact_charge φ hφ
  let c : Γ → V × Y := fun _ => Classical.arbitrary _
  let μ : Charge Γ X ℤ := (ξ.pair ν).pair (Charge.fixedPoint (Γ := Γ) c fun _ => rfl)
  obtain ⟨e,_,he⟩ := FixedGrove.identify ρ hρ X
  let p : C(F.Whole × Y,Z) :=
    ⟨fun z => ((((e z.1).1.1.1,((e z.1).1.1.2,z.2)),(e z.1).1.2),(e z.1).2),by
      have h := e.continuous.comp (continuous_fst (Y := Y))
      exact ((h.fst.fst.fst.prodMk (h.fst.fst.snd.prodMk continuous_snd)).prodMk
        h.fst.snd).prodMk h.snd⟩
  have hp (g : Γ) (z : F.Whole × Y) : p (g • z) = g • p z := by
    simp only [p,ContinuousMap.coe_mk,Prod.smul_fst,he]
    rfl
  apply Nat.dvd_antisymm (upper_bound φ hφ n)
  apply Int.natCast_dvd_natCast.mp
  apply proposition8 F ht μ hm hy hfree
  exact differences_pullback p hp ((period_dvd_iff Γ Z (period Γ Z)).mp dvd_rfl)

/-- Theorem C(a)–(c), with the same auxiliary space for every period. -/
theorem theoremC [Countable Γ] : Realizes φ hφ := by
  obtain ⟨V, _, _, _, _, ⟨ν⟩, hv⟩ := integral_factor φ hφ
  let Y := TorsionFactor Γ
  have hm : Mixing Γ Y := TorsionFactor.mixing Γ
  let η : Charge Γ Y ℚ := TorsionFactor.charge Γ
  have hy : period Γ Y = 0 := η.infinite_period
  have hfree := TorsionFactor.free Γ
  let A := V × Y
  have hf (g : Γ) (z : A) (h : g • z = z) : g = 1 :=
    hfree g (hv g z.1 (congrArg Prod.fst h)) z.2 (congrArg Prod.snd h)
  let _ : Paper1.IsCantor A := isCantor_prod_left V Y
  let _ : MeasurableSpace A := borel _
  let _ : BorelSpace A := ⟨rfl⟩
  obtain ⟨μ⟩ := common_charge φ hφ ((ν.map (Int.castRingHom ℚ)).pair η)
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    common_conclusions φ hφ hf, μ.infinite_period, fun n => ⟨end_conclusions φ hφ hf n,
    finite_period φ hφ ν hm hy hfree n, absorb_end (Y := A) φ hφ n⟩⟩

end Paper5.Fixed
