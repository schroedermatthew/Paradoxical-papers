import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.Nilpotent
import Paper5.MinimalPeriods
import Paper5.AmenableCases
import Paper5.MainResults

/-! # The period-two example of §15.2 -/
noncomputable section
namespace Paper5
open Paper1

theorem nonamenable_of_free {Γ : Type} [Group Γ] [Countable Γ]
    (φ : FreeGroup Bool →* Γ) (hφ : Function.Injective φ) : ¬IsAmenable Γ := by
  intro ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := theoremB_free_subgroup φ hφ
  obtain ⟨Z,_,_,_,_,_,_,_,hp,_⟩ := h 1 one_pos
  exact zero_ne_one ((infinite_period_of_amenable (X := Z) ha).symm.trans hp)

namespace TorsionExample

abbrev Lamps := Multiplicative (ℕ →₀ ZMod 2)
abbrev G := FreeGroup Bool × Lamps

theorem order_two : ∃ g : G, orderOf g = 2 := by
  let u : ℕ →₀ ZMod 2 := Finsupp.single 0 1
  let g : G := (1, Multiplicative.ofAdd u)
  have he : u + u = 0 := by
    ext i
    change u i + u i = 0
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
  have hg : g ^ 2 = 1 := by
    rw [sq]
    exact Prod.ext (mul_one _) (congrArg Multiplicative.ofAdd he)
  have ne : g ≠ 1 := by
    intro eq
    have h : u 0 = 0 := congrArg (fun b : G => b.2.toAdd 0) eq
    simp [u] at h
  exact ⟨g,orderOf_eq_prime hg ne⟩

theorem no_charge {X : Type} [TopologicalSpace X] [IsCantor X] [MulAction G X]
    [ContinuousConstSMul G X] (hf : IsFreeAction G X) : IsEmpty (Charge G X (ZMod 2)) := by
  obtain ⟨g,hg⟩ := order_two
  constructor
  intro μ
  have e := μ.ordersInvertible hf g (orderOf_pos_iff.mp (hg.symm ▸ (by decide : 0 < 2)))
  rw [hg] at e
  exact (show ¬ IsUnit ((2 : ℕ) : ZMod 2) by decide) e

/-- A free minimal Cantor action with two a sum of differences, one
not a sum of differences, and no normalized mod-two charge. -/
theorem period_two :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X), IsFreeAction G X ∧ MulAction.IsMinimal G X ∧
      period G X = 2 ∧ (2 : ℤ) • (1 : C(X,ℤ)) ∈ differences G X ∧
      (1 : C(X,ℤ)) ∉ differences G X ∧ IsEmpty (Charge G X (ZMod 2)) := by
  let _ : Countable Lamps := Function.Injective.countable Multiplicative.toAdd.injective
  let φ := (MonoidHom.id (FreeGroup Bool)).prod (1 : FreeGroup Bool →* Lamps)
  have inj : Function.Injective φ := fun _ _ e => congrArg Prod.fst e
  let _ : Infinite G := Infinite.of_injective φ inj
  obtain ⟨X,t,c,m,s,hf,hm,hp,_⟩ := (Exterior.free_subshift φ inj 2 (by decide)).base.model
  refine ⟨X,t,c,m,s,hf,hm,hp,(period_dvd_iff G X _).mp ?_,?_,no_charge hf⟩
  · rw [hp]; norm_num
  · intro hc
    have e := (period_dvd_iff G X 1).mpr (by simpa using hc)
    rw [hp] at e
    norm_num at e

end TorsionExample
end Paper5
