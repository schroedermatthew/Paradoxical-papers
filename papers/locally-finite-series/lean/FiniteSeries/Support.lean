import FiniteSeries.Mixed
import Mathlib.Data.Nat.Prime.Infinite

/-! # §§5.1 and 6.1. Finite lamp supports and the choice of large primes -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Lamps
open Paint

def box (I : Finset ℤ) : Subgroup (ℤ → Lamp) where
  carrier := {x | ∀ j, j ∉ I → x j = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {x y} hx hy j h => by
    change x j * y j = 1
    rw [hx _ h,hy _ h,one_mul]
  inv_mem' := fun {x} hx j h => by
    change (x j)⁻¹ = 1
    rw [hx _ h,inv_one]

theorem box_inj (I : Finset ℤ) :
    Function.Injective (fun x : box I => fun j : ↥I => x.val j.val) := by
  intro x y h
  apply Subtype.ext
  funext j
  by_cases e : j ∈ I
  · exact congrFun h ⟨_,e⟩
  exact (x.property j e).trans (y.property j e).symm

theorem finite_box (I : Finset ℤ) : (↑(box I) : Set (ℤ → Lamp)).Finite :=
  Finite.of_injective _ (box_inj I)

theorem card_box (I : Finset ℤ) : (↑(box I) : Set (ℤ → Lamp)).ncard ≤ 60^I.card := by
  let := (finite_box I).fintype
  change (↑(box I) : Set (ℤ → Lamp)).ncard ≤ _
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  have v := Fintype.card_le_of_injective _ (box_inj I)
  rw [Fintype.card_fun,Fintype.card_coe,← Nat.card_eq_fintype_card (α := Lamp),sixty] at v
  exact v

theorem local_finite (S : Set (ℤ → Lamp)) (f : S.Finite) (support : ∀ x ∈ S,
    ∃ I : Finset ℤ, x ∈ box I) : (↑(Subgroup.closure S) : Set (ℤ → Lamp)).Finite := by
  let := f.fintype
  choose I h using fun x : ↥S => support _ x.property
  apply (finite_box (Finset.univ.biUnion I)).subset
  apply (Subgroup.closure_le _).mpr
  intro x hx j hj
  exact h ⟨x,hx⟩ _ (fun l => hj (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,l⟩))

/-- Conjugate configurations have no new support. The quotient is
recognized through the kernel of the lamp-coordinate homomorphism. -/
theorem lamps_fc (N M : Subgroup G) [N.Normal] (ρ : M →* (ℤ → Lamp))
    (ker : ρ.ker = N.subgroupOf M) (support : ∀ x, ∃ I, ρ x ∈ box I) : FC N M := by
  intro x hx
  let u : M := ⟨x,hx⟩
  obtain ⟨I,hI⟩ := support u
  let B := {v : M | ∃ a : M, a*u*a⁻¹ = v}
  have sub : ρ '' B ⊆ ↑(box I) := by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    intro j hj
    rw [map_mul,map_mul,map_inv]
    change ρ a j * ρ u j * (ρ a j)⁻¹ = 1
    rw [hI j hj,mul_one,mul_inv_cancel]
  obtain ⟨V,_,f,e⟩ := ((finite_box I).subset sub).exists_subset_finite_image_eq
    (show ρ '' B ⊆ ρ '' B from Set.Subset.rfl)
  apply (f.image (fun v => QuotientGroup.mk' N v.val)).subset
  rintro _ ⟨a,ha,rfl⟩
  let w := (⟨a,ha⟩ : M)*u*(⟨a,ha⟩ : M)⁻¹
  have m : ρ w ∈ ρ '' V := by rw [e];exact ⟨w,⟨⟨a,ha⟩,rfl⟩,rfl⟩
  obtain ⟨v,hv,h⟩ := m
  have l : v*w⁻¹ ∈ ρ.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
  rw [ker] at l
  exact ⟨v,hv,QuotientGroup.eq_iff_div_mem.mpr (by rw [div_eq_mul_inv];exact l)⟩

theorem choose_prime (d : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ d^2 < logStar p := by
  obtain ⟨p,h,q⟩ := Nat.exists_infinite_primes (tower 1 (d^2)+3)
  exact ⟨p,q,by omega,lt_of_not_ge fun z => by have := star_le.mp z;omega⟩

#print axioms card_box
#print axioms local_finite
#print axioms lamps_fc
#print axioms choose_prime

end Lamps
end FiniteSeries
