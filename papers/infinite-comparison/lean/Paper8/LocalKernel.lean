import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Paper8.GreedyDefs

/-! §4.2. In a locally finite kernel a finite subgroup absorbs all
same-label differences. Retaining the chosen return move as an extra
coordinate in the count requires only distinct quotient elements for T. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8

variable {G Q X : Type} [Group G] [Group Q]

def LocalKernel (π : G →* Q) : Prop :=
  ∀ S : Finset G, (∀ g ∈ S, π g = 1) → (Subgroup.closure (S : Set G) : Set G).Finite

/-- Local finiteness expressed inside the abstract subgroup suffices. -/
theorem LocalKernel.of_ker (π : G →* Q)
    (hker : ∀ S : Finset π.ker, (Subgroup.closure (S : Set π.ker) : Set π.ker).Finite) :
    LocalKernel π := by
  intro S hs
  let lift (s : S) : π.ker := ⟨s.val, hs _ s.property⟩
  let T := univ.image lift
  let H := Subgroup.closure (T : Set π.ker)
  have h : Subgroup.closure (S : Set G) ≤ H.map π.ker.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact ⟨lift ⟨g,hg⟩,Subgroup.subset_closure (mem_image_of_mem lift (mem_univ _)),rfl⟩
  exact ((hker T).image π.ker.subtype).subset h

theorem kernelDiff_ker (π : G →* Q) (A : Finset G) (g : G) (hg : g ∈ kernelDiff π A) :
    π g = 1 := by
  obtain ⟨d,_,b,_,he,rfl⟩ := mem_kernelDiff.mp hg
  rw [map_mul,map_inv,he,inv_mul_cancel]

/-- M contains the differences from A and lies in the kernel. Hence
multiplying A by M on the right introduces no difference outside M. -/
private theorem difference_bound (π : G →* Q) (A B : Finset G)
    (M : Subgroup G) (hk : M ≤ π.ker) (hm : (B : Set G) = M)
    (ha : (kernelDiff π A : Set G) ⊆ M) :
    (kernelDiff π (A * B)).card ≤ B.card := by
  apply card_le_card
  intro g hg
  obtain ⟨d,hd,b,hb,he,rfl⟩ := mem_kernelDiff.mp hg
  obtain ⟨u,hu,m,h₁,rfl⟩ := mem_mul.mp hd
  obtain ⟨v,hv,n,h₂,rfl⟩ := mem_mul.mp hb
  have hB (z : G) : z ∈ B ↔ z ∈ M := Set.ext_iff.mp hm z
  have h₃ := (hB m).mp h₁
  have h₄ := (hB n).mp h₂
  rw [map_mul, map_mul, MonoidHom.mem_ker.mp (hk h₃), MonoidHom.mem_ker.mp (hk h₄),
    mul_one,mul_one] at he
  have h₅ : u⁻¹ * v ∈ M := ha (mem_kernelDiff.mpr ⟨u,hu,v,hv,he,rfl⟩)
  rw [hB, mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹]
  exact M.mul_mem (M.inv_mem h₃) (M.mul_mem h₅ h₄)

variable [MulAction G X]

/-- The pair (f, f t m) determines the index of t by its quotient
and then m by cancellation. No freeness of the action is used. -/
private theorem count_hits {F B : Finset G} {C : Set X} (hf : ReturnCover F C)
    (π : G →* Q) (hb : ∀ m ∈ B, π m = 1)
    (t : Fin (F.card+1) → G) (ht : Function.Injective (fun i => π (t i))) (x : X) :
    let A := univ.image fun z : F × Fin (F.card+1) => z.1.val * t z.2
    (F.card+1) * B.card ≤ F.card * ((A * B).filter (fun d => d • x ∈ C)).card := by
  intro A
  let J := Fin (F.card+1) × B
  let V := (A * B).filter fun d => d • x ∈ C
  choose f hF hC using fun z : J => hf ((t z.1 * z.2.val) • x)
  let move (z : J) := f z * t z.1 * z.2.val
  have hm (z : J) : move z ∈ V := by
    refine mem_filter.mpr ⟨mem_mul.mpr ⟨_,?_,_,z.2.property,rfl⟩,?_⟩
    · exact mem_image.mpr ⟨(⟨f z,hF z⟩,z.1),mem_univ _,rfl⟩
    · unfold move
      rw [mul_assoc, mul_smul]
      exact hC z
  let record (z : J) : F × V := (⟨f z,hF z⟩,⟨move z,hm z⟩)
  have hi : Function.Injective record := by
    intro z w he
    have h₁ : f z = f w := congrArg (fun y => y.1.val) he
    have h₂ : move z = move w := congrArg (fun y => y.2.val) he
    unfold move at h₂
    rw [h₁, mul_assoc, mul_assoc, mul_right_inj] at h₂
    have h₃ := congrArg π h₂
    rw [map_mul, map_mul, hb _ z.2.property, hb _ w.2.property, mul_one,mul_one] at h₃
    have h₄ := ht h₃
    rw [h₄] at h₂
    exact Prod.ext h₄ (Subtype.ext (mul_left_cancel h₂))
  have h := Fintype.card_le_of_injective record hi
  simpa only [J,V,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using h

/-- The one-source counting inequality from §4.2. -/
theorem local_kernel_count [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
    (hk : LocalKernel π) {F : Finset G} {C : Set X} (hf : ReturnCover F C) :
    ∃ D : Finset G, ∀ x : X,
      (kernelDiff π D).card < (D.filter (fun d => d • x ∈ C)).card := by
  choose t ht using fun i : Fin (F.card+1) => hs (Infinite.natEmbedding Q i.val)
  have hi : Function.Injective (fun i => π (t i)) := by
    intro i j he
    exact Fin.ext ((Infinite.natEmbedding Q).injective ((ht i).symm.trans (he.trans (ht j))))
  let A := univ.image fun z : F × Fin (F.card+1) => z.1.val * t z.2
  let M := Subgroup.closure (kernelDiff π A : Set G)
  have hm : (M : Set G).Finite := hk _ (kernelDiff_ker π A)
  have hker : M ≤ π.ker :=
    (Subgroup.closure_le _).mpr (fun _ hg => kernelDiff_ker π A _ hg)
  let B := hm.toFinset
  have hb (m) (h : m ∈ B) : π m = 1 := hker (hm.mem_toFinset.mp h)
  have hpos : 0 < B.card := card_pos.mpr ⟨1,hm.mem_toFinset.mpr M.one_mem⟩
  refine ⟨A * B,fun x => ?_⟩
  apply lt_of_le_of_lt (difference_bound π A B M hker hm.coe_toFinset Subgroup.subset_closure)
  apply Nat.lt_of_mul_lt_mul_left (a := F.card)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos).trans_le
    (count_hits hf π hb t hi x)

end Paper8
