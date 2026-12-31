import Paper5.ExteriorMap

/-! # Linking the exterior to the common-ray argument in §13.4 -/

noncomputable section
namespace Paper5.Exterior
open Classical Finset
open scoped Grove

variable {G : Type} [Group G] {k : ℕ} {d : Basis G k}

def Basis.first (d : Basis G k) : FreeGroup (Fin (k+1)) →* G :=
  d.map.comp (FreeGroup.map early)

theorem Basis.first_inj (d : Basis G k) : Function.Injective d.first :=
  d.inj.comp (FreeGroup.map_injective early_inj)

theorem Basis.first_of (d : Basis G k) (i : Fin (k+1)) :
    d.first (FreeGroup.of i) = d.pos (early i) := by
  simp [Basis.first,Basis.pos,Basis.step,FreeGroup.of]

namespace Family
variable (F : Family d (ColorSpace G))

def active : Set (ColorSpace G) := {x | 1 ∉ (F.data x).P}

def residual : C(ColorSpace G,ℤ) := ⟨fun x => (F.data x).b 1,(F.lc_b 1).continuous⟩

/-- The required instance of Lemma 7 for the exterior forest. -/
def Descent : Prop :=
  ∀ m : ℤ, m • (1 : C(F.Omega,ℤ)) ∈ differences G F.Omega →
    ∃ a : C(ColorSpace G,ℤ), (∀ x, ∀ i ∈ (F.data x).selected 1, a ((d.pos i)⁻¹ • x) = a x) ∧
      m • 1 - a * F.residual ∈ differences G _

theorem off (x) (h : x ∉ F.active) : F.residual x = 0 := by
  have ht : 1 ∈ (F.data x).P := not_not.mp h
  exact sub_eq_zero.mpr ((F.data x).fixed 1 ht).symm

theorem common_choices (a : C(ColorSpace G,ℤ))
    (edge : ∀ x, ∀ i ∈ (F.data x).selected 1, a ((d.pos i)⁻¹ • x) = a x)
    : Shared.CommonStep d.first F.active a := by
  intro x hx y hy
  have overlap := selected_overlap (F.data x) (F.data y) hx hy
  have hk := (F.data x).hk
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by omega) overlap)
  obtain ⟨hl,u⟩ := mem_inter.mp (mem_inter.mp hi).1
  have w := (mem_inter.mp (mem_inter.mp hi).2).2
  obtain ⟨j,_,rfl⟩ := mem_image.mp hl
  have step (z : ColorSpace G) (hz : early j ∈ (F.data z).selected 1) :
      j ∈ Shared.choices d.first F.active a z := by
    change (d.first (FreeGroup.of j))⁻¹ • z ∈ F.active ∧
      a ((d.first (FreeGroup.of j))⁻¹ • z) = a z
    rw [d.first_of]
    refine ⟨?_,edge z _ hz⟩
    change 1 ∉ (F.data _).P
    rw [F.holes,inv_inv,mul_one]
    simpa using ((F.data z).endpoints hz).2
  exact ⟨j,step x u,step y w⟩

end Family
end Paper5.Exterior
