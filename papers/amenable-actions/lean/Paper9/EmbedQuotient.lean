import Paper9.EmbedDimension
import Paper9.StabilizerGlue

/-! Theorem 22 is isolated by its free-action conclusion. For
use with a finite kernel we realize the orbit quotient as a subspace
of representatives selected by the continuous lexicographic minimum. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed

def FreeDimension (Q : Type) [Group Q] :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    [SecondCountableTopology Y] [MulAction Q Y] [ContinuousConstSMul Q Y],
    Free Q Y → ∃ b, Dimension Q Y b

variable {G Q X Y : Type} [Group G] [Group Q] [TopologicalSpace X] [MulAction G X]

structure Projection (G Q X Y : Type) [Group G] [Group Q] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] (ρ : G →* Q) where
  π : X → Y
  sec : Y → X
  right : Function.RightInverse sec π
  cont : Continuous π
  sec_cont : Continuous sec
  lift : Q → G
  surj : Function.RightInverse lift ρ
  congr : ∀ g h, ρ g = ρ h → ∀ x y, π x = π y → π (g • x) = π (h • y)

namespace Projection
variable [TopologicalSpace Y] {ρ : G →* Q} (p : Projection G Q X Y ρ)

def op (q : Q) (y : Y) : Y := p.π (p.lift q • p.sec y)

theorem op_proj (g : G) (x : X) : p.op (ρ g) (p.π x) = p.π (g • x) :=
  p.congr _ _ (p.surj _) _ _ (p.right _)

abbrev action : MulAction Q Y where
  smul := p.op
  one_smul y := by
    change p.op 1 y = y
    have e := p.op_proj 1 (p.sec y)
    rwa [map_one,p.right,one_smul,p.right] at e
  mul_smul q r y := by
    change p.op (q*r) y = p.op q (p.op r y)
    have e := p.op_proj (p.lift q * p.lift r) (p.sec y)
    rwa [map_mul,p.surj,p.surj,p.right,mul_smul,← p.op_proj (p.lift q),p.surj] at e

theorem continuous [ContinuousConstSMul G X] :
    let := p.action
    ContinuousConstSMul Q Y :=
  let := p.action
  ⟨fun q => p.cont.comp ((continuous_const_smul (p.lift q)).comp p.sec_cont)⟩

end Projection

theorem finite_selector [ContinuousConstSMul G X] (d : Digits X) (K : Subgroup G) [Finite K] :
    ∃ s : X → X, Continuous s ∧ (∀ x, ∃ g ∈ K, g • x = s x) ∧
      ∀ x y, s x = s y ↔ ∃ g ∈ K, g • x = y := by
  let D := (Set.toFinite (K : Set G)).toFinset
  have mem (g : G) : g ∈ D ↔ g ∈ K := by simp [D]
  obtain ⟨s,cs,sel⟩ := d.select (fun _ => D) (fun _ => Eventually.of_forall fun _ => rfl)
    (fun g x => g • x) continuous_const_smul (fun _ => ⟨1,(mem _).mpr K.one_mem⟩)
  have a (x : X) : ∃ g ∈ K, g • x = s x := by
    obtain ⟨g,hg,e⟩ := (sel x).1
    exact ⟨g,(mem _).mp hg,e⟩
  refine ⟨s,cs,a,fun x y => ⟨fun e => ?_,?_⟩⟩
  · obtain ⟨u,hu,eu⟩ := a x
    obtain ⟨v,hv,ev⟩ := a y
    exact ⟨v⁻¹*u,K.mul_mem (K.inv_mem hv) hu,by rw [mul_smul,eu,e,← ev,inv_smul_smul]⟩
  rintro ⟨g,hg,rfl⟩
  apply d.unique (sel x) (sel (g • x))
  ext y
  rw [mem_images,mem_images]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u*g⁻¹,(mem _).mpr (K.mul_mem ((mem u).mp hu) (K.inv_mem hg)),
      by rw [mul_smul,inv_smul_smul]⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨u*g,(mem _).mpr (K.mul_mem ((mem u).mp hu) hg),mul_smul ..⟩

variable [ContinuousConstSMul G X]

theorem finite_projection (d : Digits X) (ρ : G →* Q) (sur : Function.Surjective ρ)
    [Finite ρ.ker] :
    ∃ (V : Set X) (p : Projection G Q X V ρ),
      ∀ x y, p.π x = p.π y ↔ ∃ g ∈ ρ.ker, g • x = y := by
  obtain ⟨s,c,h,e⟩ := finite_selector d ρ.ker
  let V := Set.range s
  let π : X → V := fun x => ⟨_,Set.mem_range_self x⟩
  have r : Function.RightInverse (Subtype.val : V → X) π := by
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext ((e _ _).mpr (h x)).symm
  have eq (x y : X) : π x = π y ↔ ∃ g ∈ ρ.ker, g • x = y :=
    Subtype.ext_iff.trans (e _ _)
  choose l hl using sur
  refine ⟨V,⟨π,Subtype.val,r,c.subtype_mk _,continuous_subtypeVal,l,hl,?_⟩,eq⟩
  intro g u a x y b
  obtain ⟨v,hv,rfl⟩ := (eq _ _).mp b
  rw [MonoidHom.mem_ker] at hv
  exact (eq _ _).mpr ⟨u*v*g⁻¹,by simp [MonoidHom.mem_ker,a,hv],
    by rw [mul_smul,inv_smul_smul,mul_smul]⟩

end Paper9.Embed
