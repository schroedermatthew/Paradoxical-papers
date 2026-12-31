import Paper5.BoundaryModel
import Paper5.Vertex

/-!
# Paper 5, Theorem C. Simultaneous realization

The torsion-free case follows directly from charges. In general we
separate the mixing torsion factor and use Proposition 8 for the
one-layer forest of cosets of the embedded free subgroup.
-/

noncomputable section

namespace Paper5.Scale

open Paper4 TopologicalSpace

attribute [local instance] shift shiftSmul shiftCont

variable {Γ : Type} [Group Γ] (φ : Base →* Γ) (hφ : Function.Injective φ)

/-- The simultaneous conclusions of Theorem C(a)–(c), with one common
infinite-period model and explicit finite models for every positive count. -/
def Realizes : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : Paper1.IsCantor Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : MulAction Γ Y)
      (_ : ContinuousConstSMul Γ Y),
    conclusions Γ (common φ hφ Y) ∧ period Γ (common φ hφ Y) = 0 ∧
    ∀ n : ℕ, conclusions Γ (common φ hφ Y × endFactor φ hφ n) ∧
      period Γ (common φ hφ Y × endFactor φ hφ n) = n + 1 ∧
      ∃ e : common φ hφ Y ≃ᵐ (common φ hφ Y × endFactor φ hφ n),
        ∀ (g : Γ) z, e (g • z) = g • e z

include hφ in
theorem infinite_order_a : ¬ IsOfFinOrder (φ a) := by
  intro h
  obtain ⟨k, hk, he⟩ := h.exists_pow_eq_one
  have e : a ^ k = 1 := hφ (by rw [map_pow, he, map_one])
  let p : Base →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have h₁ : p a = Multiplicative.ofAdd 1 := by unfold p a; rw [FreeGroup.lift_apply_of]
  have h₂ := congrArg p e
  rw [map_pow, map_one, h₁, ← ofAdd_nsmul, Nat.smul_one_eq_cast] at h₂
  have h₃ : (k : ℤ) = 0 := congrArg Multiplicative.toAdd h₂
  omega

variable [Countable Γ]

/-- Theorem C(a)–(c), with no descent assumption for a torsion-free group. -/
theorem theoremC_torsionFree [IsMulTorsionFree Γ] : Realizes φ hφ := by
  have : Infinite Γ := by
    by_contra! h
    exact infinite_order_a φ hφ (isOfFinOrder_of_finite _)
  obtain ⟨Y, t, c, m, b, a', s, hc, hp, he⟩ := common_family φ hφ
  refine ⟨Y, t, c, m, b, a', s, hc, hp, fun n => ?_⟩
  obtain ⟨h₁, _, h₂, h₃⟩ := he n
  exact ⟨h₁, h₂ fun g hg => by simp [hg.eq_one'], h₃⟩

/-- The factor of Lemma 4 contributed by elements of infinite order. -/
theorem integral_factor (φ : Base →* Γ) (hφ : Function.Injective φ) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : Paper1.IsCantor V)
        (_ : MulAction Γ V) (_ : ContinuousConstSMul Γ V),
      Nonempty (Charge Γ V ℤ) ∧ ∀ (g : Γ) (v : V), g • v = v → IsOfFinOrder g := by
  let I := {g : Γ // ¬ IsOfFinOrder g} × ℕ
  let _ : Nonempty {g : Γ // ¬ IsOfFinOrder g} := ⟨⟨φ a, infinite_order_a φ hφ⟩⟩
  let M := fun i : I => Moving.infiniteModel (R := ℤ) i.1.val i.1.property
  let Z := fun i : I => Coind (Subgroup.zpowers i.1.val) (M i).V
  let hμ (i : I) : Charge Γ (Z i) ℤ := Coind.chargeValue (M i).charge
  refine ⟨∀ i, Z i, inferInstance, cantor_product Z, inferInstance, inferInstance,
    ⟨Charge.productValue hμ⟩, ?_⟩
  intro g v h
  by_contra hg
  let i : I := (⟨g,hg⟩,0)
  have e : g • v i = v i := congrFun h i
  exact (M i).moves (Coind.eval (v i))
    ((Coind.eval_smul (Moving.generator g) (v i)).symm.trans (congrArg Coind.eval e))

end Paper5.Scale
