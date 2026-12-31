import Paper9.CutFolner
import Paper8.FolnerHall
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Amenability passes to every homomorphic image of a subgroup.
Pull the two disjoint copies from Paper 8 through a coset selector. -/

open Finset
open scoped Pointwise Classical
noncomputable section
namespace Paper9.OrbitG

variable {G Q : Type} [Group G] [Group Q]

theorem retract (D : Subgroup G) :
    ∃ f : G → D, ∀ u : D, ∀ x, f (u.val * x) = u * f x := by
  let a (g : G) := (QuotientGroup.mk g⁻¹ : G ⧸ D)
  have e (g : G) : g * (a g).out ∈ D := by
    simpa only [inv_inv] using
      (QuotientGroup.eq (s := D) (a := g⁻¹) (b := (a g).out)).mp
        (QuotientGroup.out_eq' (a g)).symm
  refine ⟨fun x => ⟨_,e x⟩,fun u x => Subtype.ext ?_⟩
  have h : a (u.val * x) = a x := by
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_inv,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
    exact D.inv_mem u.property
  change u.val * x * (a (u.val * x)).out = u.val * (x * (a x).out)
  rw [h,mul_assoc]

theorem amenable_section (h : Amenable G) (D : Subgroup G)
    (ρ : D →* Q) (sur : Function.Surjective ρ) : Amenable Q := by
  by_contra bad
  obtain ⟨I,inst,g,B,over,sep⟩ := Paper8.folner_hall bad
  obtain ⟨f,ef⟩ := retract D
  choose t ht using fun i => sur (g i)
  let T := insert 1 (univ.image (fun i => (t i).val))
  obtain ⟨F,_,lt⟩ := h T (mem_insert_self _ _) 1 zero_lt_one
  have s (x : G) : ∃ i : Bool → I, Function.Injective i ∧ ∀ b, ρ (f x) ∈ B (i b) := by
    obtain ⟨i,j,n,a,b⟩ := over (ρ (f x))
    refine ⟨fun d => if d then i else j,?_,?_⟩
    · intro d e
      cases d <;> cases e <;> simp [n,n.symm]
    intro d
    cases d <;> simp [a,b]
  choose i inj mem using s
  let l (p : Bool × F) := i p.2.val p.1
  let d (p : Bool × F) : ↥(T * F) := ⟨(t (l p)).val * p.2.val,
    mem_mul.mpr ⟨_,mem_insert_of_mem (mem_image_of_mem _ (mem_univ (l p))),_,p.2.property,rfl⟩⟩
  have di : Function.Injective d := by
    intro p q eq
    have m : (t (l p)).val * p.2.val = (t (l q)).val * q.2.val := congrArg Subtype.val eq
    have a := congrArg (fun x => ρ (f x)) m
    simp only [ef,map_mul,ht] at a
    have b : l p = l q := sep _ _ _ _ (mem _ _) (mem _ _) a
    rw [b] at m
    have c : p.2 = q.2 := Subtype.ext (mul_left_cancel m)
    refine Prod.ext (inj p.2.val ?_) c
    rw [show i p.2.val p.1 = l p from rfl,b,c]
  have bound : 2 * F.card ≤ (T * F).card := by
    simpa using Fintype.card_le_of_injective d di
  have bd : (2 : ℝ) * F.card ≤ (T * F).card := by exact_mod_cast bound
  linarith

end Paper9.OrbitG
