import Paper8.RankExamples
import Paper8.RankExampleCopies
import Paper8.RankExampleFamily
import Paper8.GrowthBridge

/-! §§7.4, 10.3. Restate the growth exclusions with the quantifiers of
Theorem A(a), using finitely generated subgroups. State the exclusions
for the ambient groups directly as well as for all their finite-index
subgroups. -/

open Finset
open scoped Classical
namespace Paper8
variable {G : Type} [Group G]

namespace Dyadic

def Neither (G : Type) [Group G] : Prop :=
  (∀ {Q : Type} [Group Q] (π : G →* Q), Function.Surjective π →
    ∀ {p : ℕ}, Towers Q p → ∀ b, ¬ SubgroupGrowth π b) ∧ ¬SubgroupTowers G

theorem Outside.finiteIndex (h : Outside G) (Δ : Subgroup G) [hf : Δ.FiniteIndex] :
    Neither Δ := by
  obtain ⟨a,b⟩ := h Δ hf
  refine ⟨?_,b⟩
  intro Q _ π sur p tower d growth
  exact a π sur tower d ((polyKernel_iff_subgroupGrowth π d).mpr growth)

theorem Outside.ambient (h : Outside G) : Neither G := by
  obtain ⟨a,b⟩ := h (⊤ : Subgroup G) inferInstance
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  constructor
  · intro Q _ π sur p tower d growth
    have poly := (polyKernel_iff_subgroupGrowth π d).mpr growth
    apply a (π.comp e.toMonoidHom) (sur.comp e.surjective) tower d
    exact poly.descend e.symm.toMonoidHom e.symm.surjective _ (fun g => by simp)
  · intro yes
    apply b
    intro S hs
    obtain ⟨H,p,hp,ht,hi⟩ := yes (S.image e) (hs.image _)
    let eqv := Subgroup.subgroupOfEquivOfLe (show H ≤ (⊤ : Subgroup G) from le_top)
    refine ⟨H.subgroupOf ⊤,p,hp,ht.of_mulEquiv eqv.symm,?_⟩
    apply (hi.image e.symm.injective.injOn).mono
    rintro _ ⟨g,hg,rfl⟩ s hS
    change e (s * e.symm g * s⁻¹) ∈ H
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply]
    exact hg _ (mem_image_of_mem e hS)

theorem first_example : ComparisonProperty First ∧ Neither First ∧
    ∀ Δ : Subgroup First, Δ.FiniteIndex → Neither Δ :=
  ⟨first_comparison,first_outside.ambient,fun Δ _ => first_outside.finiteIndex Δ⟩

theorem second_example : ComparisonProperty Second ∧ Neither Second ∧
    ∀ Δ : Subgroup Second, Δ.FiniteIndex → Neither Δ :=
  ⟨second_comparison,second_outside.ambient,fun Δ _ => second_outside.finiteIndex Δ⟩

end Dyadic

theorem Jordan.failure_of_growth {Q : Type} [Group Q]
    (ι : Jordan.Kernel →* G) (hinj : Function.Injective ι)
    (π : G →* Q) (sub : ι.range ≤ π.ker) (b : ℕ → ℕ) : ¬ SubgroupGrowth π b :=
  fun h => Jordan.not_polykernel ι hinj π sub b ((polyKernel_iff_subgroupGrowth π b).mpr h)

end Paper8
