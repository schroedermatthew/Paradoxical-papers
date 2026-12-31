import Paper8.SeriesSeven

/-! Theorem A(e). Lift each finite generating set to get the torsion
hypothesis of Theorem 7 from the hypothesis on the original group. -/

open Finset TensorProduct
open scoped Classical IsMulCommutative
namespace Paper8
variable {G R Q : Type} [Group G] [Group R] [Group Q]

def AmbientOrbits (ρ : G →* R) (A : Subgroup R) : Prop :=
  ∀ T : Finset G, ∀ x ∈ A, IsOfFinOrder x →
    (Set.range fun g : Subgroup.closure (T : Set G) => ρ g.val * x * (ρ g.val)⁻¹).Finite

theorem AmbientOrbits.descend {ρ : G →* R} {A : Subgroup R}
    (h : AmbientOrbits ρ A) (hs : Function.Surjective ρ) : TorsionOrbits A := by
  intro S x hx ht
  obtain ⟨T,rfl,_⟩ := Layer.lift_moves (X := G) ρ hs S
  apply (h T x hx ht).subset
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  rw [coe_image,← MonoidHom.map_closure] at hg
  obtain ⟨w,hw,rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨⟨w,hw⟩,rfl⟩

def AmbientStep (M B : Subgroup G) : Prop :=
  ∀ [_n : M.Normal],
    let ρ := QuotientGroup.mk' M
    let A := B.map ρ
    ∃ _ : IsMulCommutative A, FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive A) ∧ AmbientOrbits ρ A

theorem HasSeries.rank {N : Subgroup G} (h : HasSeries N AmbientStep) : HasSeries N RankStep := by
  obtain ⟨ι,lo,wf,M,mono,norm,sub,top,step⟩ := h
  refine ⟨ι,lo,wf,M,mono,norm,sub,top,fun i => ?_⟩
  rcases step i with bot | lim | ⟨j,hj,good⟩
  · exact Or.inl bot
  · exact Or.inr (Or.inl lim)
  refine Or.inr (Or.inr ⟨j,hj,?_⟩)
  intro n
  obtain ⟨comm,rank,tor⟩ := @good n
  exact ⟨comm,rank,tor.descend (QuotientGroup.mk'_surjective _)⟩

theorem theoremA_e (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) (h : HasSeries π.ker AmbientStep) :
    ComparisonProperty G :=
  theorem7_second π hs hq h.rank

theorem theoremA_e_index (H : Subgroup G) [H.FiniteIndex] (π : H →* Q)
    (hs : Function.Surjective π) (hq : SubgroupTowers Q) (h : HasSeries π.ker AmbientStep) :
    ComparisonProperty G :=
  finiteIndex_comparison H (theoremA_e π hs hq h)

end Paper8
