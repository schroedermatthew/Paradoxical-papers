import Paper8.AbelianBound
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Tactic.Group

/-! §7.1. Apply Lemma 5 to conjugation on a normal abelian subgroup.
Transport the bound back to products in the ambient group. -/

open Finset TensorProduct
open scoped Classical Pointwise IsMulCommutative
noncomputable section
namespace Paper8
variable {Γ : Type} [Group Γ] (A : Subgroup Γ) [A.Normal] [IsMulCommutative A]

namespace Abelian

def act (g : Γ) : AddAut (Additive A) :=
  MulEquiv.toAdditive (MulAut.conjNormal g)

def val (x : Additive A) : Γ := x.toMul.val

omit [A.Normal] [IsMulCommutative A] in
lemma val_inj : Function.Injective (val A) :=
  Subtype.val_injective.comp Additive.toMul.injective

omit [IsMulCommutative A] in
theorem act_val (g : Γ) (x : Additive A) :
    val A (act A g x) = g * val A x * g⁻¹ := MulAut.conjNormal_apply _ _

omit [IsMulCommutative A] in
theorem generated (S : Finset Γ)
    (g : AddSubgroup.closure (Set.range fun s : S => act A s.val)) :
    ∃ b ∈ Subgroup.closure (S : Set Γ), g.val = act A b := by
  let H := Subgroup.closure (S : Set Γ)
  have h : ∀ g ∈ AddSubgroup.closure (Set.range fun s : S => act A s.val),
      ∃ b ∈ H, g = act A b := by
    intro a ha
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨s,rfl⟩ := ha
      exact ⟨s.val,Subgroup.subset_closure s.property,rfl⟩
    | zero =>
      refine ⟨1,H.one_mem,?_⟩
      simp only [act,map_one]
      rfl
    | add a b _ _ h₁ h₂ =>
      obtain ⟨u,hu,rfl⟩ := h₁
      obtain ⟨v,hv,rfl⟩ := h₂
      exact ⟨u*v,H.mul_mem hu hv,by unfold act; rw [map_mul]; rfl⟩
    | neg a _ h₁ =>
      obtain ⟨u,hu,rfl⟩ := h₁
      exact ⟨u⁻¹,H.inv_mem hu,by unfold act; rw [map_inv]; rfl⟩
  exact h _ g.property

theorem torsion_orbits (S : Finset Γ)
    (ht : ∀ x ∈ A, IsOfFinOrder x →
      (Set.range fun g : Subgroup.closure (S : Set Γ) => g.val * x * g.val⁻¹).Finite) :
    FiniteTorsionOrbits (fun s : S => act A s.val) := by
  intro x hx
  have tx : IsOfFinOrder (val A x) :=
    A.subtype_injective.isOfFinOrder_iff.mpr (isOfFinAddOrder_ofMul_iff.mp hx)
  apply Set.Finite.of_finite_image (f := val A) _ (val_inj A).injOn
  apply (ht _ x.toMul.property tx).subset
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  obtain ⟨b,hb,he⟩ := generated A S g
  exact ⟨⟨b,hb⟩,by change _ = val A (g.val x); rw [he,act_val]; rfl⟩

omit [IsMulCommutative A] in
theorem transport {Z : Finset Γ} {W B : Finset (Additive A)}
    (hZ : ∀ z ∈ Z, ∃ w ∈ W, val A w = z)
    (s : Γ) :
    (Z * (B.image (val A))⁻¹ * {s} * B.image (val A)).card ≤
      (W - B + B.image (act A s)).card := by
  let p (x : Additive A) := val A x * s
  apply le_trans _ (card_image_le (f := p))
  apply card_le_card
  intro y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hy
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_mul.mp ha
  have ed := mem_singleton.mp hd
  subst d
  obtain ⟨z,hz,e,he,rfl⟩ := mem_mul.mp hc
  obtain ⟨w,hw,rfl⟩ := hZ z hz
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨w-u+act A s t,mem_add.mpr
    ⟨_,mem_sub.mpr ⟨_,hw,_,hu,rfl⟩,_,mem_image_of_mem _ ht,rfl⟩,?_⟩
  rw [sub_eq_add_neg]
  change val A w * (val A u)⁻¹ * val A (act A s t) * s = _
  rw [act_val]
  group

end Abelian

open Abelian

/-- Lemma 5 in ambient multiplicative notation. The final factor s
on the right of the expanded sumset preserves its cardinality. -/
theorem lemma5_conjugation [FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive A)] (S : Finset Γ)
    (ht : ∀ x ∈ A, IsOfFinOrder x →
      (Set.range fun g : Subgroup.closure (S : Set Γ) => g.val * x * g.val⁻¹).Finite) :
    ∃ J : ℕ, 0 < J ∧ ∀ Z : Finset Γ, (∀ z ∈ Z, z ∈ A) →
      ∃ B : Finset Γ, B.Nonempty ∧ (∀ b ∈ B, b ∈ A) ∧
        ∀ s ∈ S, (Z * B⁻¹ * {s} * B).card ≤ J * B.card := by
  obtain ⟨J,hJ,good⟩ := lemma5 _ (torsion_orbits A S ht)
  refine ⟨J,hJ,fun Z hZ => ?_⟩
  let w (z : Z) : Additive A := Additive.ofMul ⟨z.val,hZ _ z.property⟩
  let W := univ.image w
  obtain ⟨B,hB,_,bound⟩ := good W
  refine ⟨B.image (val A),hB.image _,?_,fun s hs => ?_⟩
  · intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact x.toMul.property
  · rw [card_image_of_injective _ (val_inj A)]
    have lift : ∀ z ∈ Z, ∃ v ∈ W, val A v = z := fun z hz =>
      ⟨w ⟨z,hz⟩,mem_image_of_mem w (mem_univ (⟨z,hz⟩ : Z)),rfl⟩
    refine (transport A lift s).trans ?_
    have e : (fun a b : Additive A => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Additive A)) := Subsingleton.elim _ _
    have hb := bound ⟨s,hs⟩
    rw [e] at hb
    exact hb

end Paper8
