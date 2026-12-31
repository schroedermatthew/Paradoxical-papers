import FiniteSeries.Projection
import FiniteSeries.Mixed

/-! # §6.1. Translating the two reflection generators and separating the lamps -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)


def a : reflections χ :=
  ⟨put χ (A 0) (by rw [gen_mem];exact .inl ⟨0,by simp [rangeI],rfl⟩),
    (refl_iff χ _).mpr ⟨rfl,rfl⟩⟩

def b : reflections χ :=
  ⟨put χ (B 0) (by rw [gen_mem];exact .inr (.inl ⟨0,by simp [rangeI],rfl⟩)),
    (refl_iff χ _).mpr ⟨rfl,rfl⟩⟩

def lamp : Lamp →* group χ :=
  ((inl : Base →* World χ).comp (light 0)).codRestrict (group χ) (fun u =>
    Subgroup.subset_closure (.inr ⟨_,(gen_mem _ _).mpr
      (.inr (.inr ⟨0,by simp [rangeI],u,rfl⟩)),rfl⟩))

theorem lamp_inj : Function.Injective (lamp χ) := by
  intro x y e
  exact light_inj 0 (congrArg (fun g : group χ => g.val.left) e)

theorem run (q : Q) (u : (χ q).toAdd = 1) (z : ℤ) (x : Base) :
    (inr q : World χ)^z * inl x * ((inr q)^z)⁻¹ = inl (shift z x) := by
  rw [← map_zpow,← map_inv,← SemidirectProduct.inl_aut]
  change inl (shift (χ (q^z)).toAdd x) = _
  simp [u]

theorem disjoint_lamps (q : Q) (u : (χ q).toAdd = 1) :
    ∀ n : ℕ, 0 < n → ∀ x y : Lamp, lamp χ x * Paint.Forward (up χ q) (lamp χ y) n =
      Paint.Forward (up χ q) (lamp χ y) n * lamp χ x := by
  intro n hn x y
  apply Subtype.ext
  have m : (Paint.Forward (up χ q) (lamp χ y) n).val = inl (light n y) := by
    have e := run χ q u (n:ℤ) (light 0 y)
    rw [zpow_natCast,shift_light,zero_add] at e
    exact e
  rw [Subgroup.coe_mul,Subgroup.coe_mul,m]
  change (inl (light 0 x) : World χ) * inl (light n y) = inl (light n y) * inl (light 0 x)
  rw [← map_mul,← map_mul,inl_inj]
  apply Prod.ext
  · rfl
  funext i
  by_cases h : i = 0
  · simp [light,h,show 0 ≠ (n : ℤ) by omega]
  simp [light,h]

end FiniteSeries.Model
