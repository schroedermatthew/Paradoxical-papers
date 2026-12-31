import Paper5.FixedConclusion
import Paper5.TwoForestsModels
import Paper5.ReductionTheorem
import Paper5.AmenableComparison

/-!
# Consequences with no descent assumptions

Theorem C includes all positive periods, the infinite period, the Borel
maps, the two pieces per target and the exact-group refinement.
The common-family assertion of B follows in the free-subgroup case.
-/

namespace Paper5
variable {Γ : Type} [Group Γ] [Countable Γ]

/-- Theorem C, including the optional conclusion for exact groups. -/
theorem theoremC (φ : Scale.Base →* Γ) (hφ : Function.Injective φ) :
    Simultaneous Γ := (Fixed.theoremC φ hφ).simultaneous

omit [Countable Γ] in
theorem Simultaneous.models (h : Simultaneous Γ) :
    Arrows.Models Γ (fun k d => d = k) := by
  obtain ⟨X,t,c,m,b,a,s,hx,hp,ha,rest⟩ := h
  refine ⟨X,t,c,m,b,a,s,hx.2.1,hp,ha,fun k hk => ?_⟩
  obtain ⟨Z,t',c',m',b',a',s',hz,p,q,e⟩ := rest k hk
  exact ⟨Z,t',c',m',b',a',s',hz.2.1,p,q,e⟩

theorem theoremB_free_subgroup (φ : Scale.Base →* Γ) (hφ : Function.Injective φ) :
    Arrows.Models Γ (fun k d => d = k) :=
  (theoremC φ hφ).models

theorem theoremD_endpoints (hg : ¬Paper1.IsAmenable Γ) :
    Reduction.Model Γ 0 ∧ Reduction.Model Γ 1 ∧ Reduction.Subshift Γ 1 := by
  have : Infinite Γ := Reduction.infinite hg
  exact ⟨Reduction.infinite_model Γ,(Reduction.base_one hg).model,(Reduction.base_one hg).subshift⟩

end Paper5
