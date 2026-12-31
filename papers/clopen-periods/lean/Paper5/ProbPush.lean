import Paper5.ProbField

/-!
# Simultaneous returns for the colors and the probability fields
-/

namespace Paper5.Insert
open Set Topology TopologicalSpace AmenableModel
variable {Γ B : Type} [Group Γ] [Countable Γ] [Infinite Γ]
  [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
  [CompactSpace B] [MetrizableSpace B] [ZeroDimensionalSpace B] [MulAction.IsMinimal Γ B]

abbrev Source (Γ B : Type) [Group Γ] :=
  (B × ColorSpace Γ) × (Index Γ → Values Γ)

def admiss (L : Index Γ → Layer Γ) (r : ℝ) : Set (Source Γ B) :=
  {x | ∀ i, (L i).Good r (x.2 i)}

theorem push (L : Index Γ → Layer Γ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (O : Set (Source Γ B)) (ho : IsOpen O) (hne : (O ∩ admiss L r).Nonempty) :
    ∃ t > 0, t ≤ 1 ∧ ∃ T : C(Source Γ B,Source Γ B), (∀ (g : Γ) x, T (g • x) = g • T x) ∧
      MapsTo T (admiss L t) (admiss L r) ∧
        ∃ H : Finset Γ, ∀ x ∈ admiss L t, ∃ g ∈ H, g⁻¹ • T x ∈ O := by
  classical
  obtain ⟨⟨w,p⟩,hw,hp⟩ := hne
  obtain ⟨V,hv,Q,hq,sub⟩ := Filter.mem_prod_iff.mp
    (show O ∈ 𝓝 w ×ˢ 𝓝 p by rw [← nhds_prod_eq]; exact ho.mem_nhds hw)
  rw [nhds_pi,Filter.mem_pi'] at hq
  obtain ⟨I,U,hU,sub'⟩ := hq
  choose K hK install using fun i => (L i).install (A := Source Γ B) (fun x => x.2 i)
    ((continuous_apply i).comp continuous_snd) (fun _ _ => rfl) hr (hp i) (hU i)
  have hk : (⋃ i ∈ I, K i).Finite := I.finite_toSet.biUnion (fun i _ => hK i)
  obtain ⟨D,hd,sep,⟨H,hh⟩,f,he,hf⟩ :=
    return_map isOpen_interior ⟨w,mem_interior_iff_mem_nhds.mpr hv⟩ hk
  let E : Set (Source Γ B) := Prod.fst ⁻¹' D
  have hs : Separated E (⋃ i ∈ I, K i) := fun x => sep x.1
  have one (i : Index Γ) :
      ∃ a : C(Source Γ B, Values Γ), (∀ (g : Γ) x, a (g • x) = g • a x) ∧
        (∀ x ∈ E, i ∈ I → a x ∈ U i) ∧
        ∀ x, (L i).Good (r/2) (x.2 i) → (L i).Good r (a x) := by
    by_cases hi : i ∈ I
    · obtain ⟨a,ha,h₁,h₂⟩ := install i E (hd.preimage continuous_fst)
        (hs.mono (subset_biUnion_of_mem hi))
      exact ⟨a,ha,fun x hx _ => h₁ x hx,h₂⟩
    exact ⟨⟨fun x => x.2 i,(continuous_apply i).comp continuous_snd⟩,fun _ _ => rfl,
      fun _ _ h => (hi h).elim,fun _ hx => (L i).weaken (by linarith) hx⟩
  choose a ha h₁ h₂ using one
  let T : C(Source Γ B,Source Γ B) :=
    ⟨fun x => (f x.1,fun i => a i x),(f.continuous.comp continuous_fst).prodMk
      (continuous_pi fun i => (a i).continuous)⟩
  have eq (g : Γ) (x) : T (g • x) = g • T x :=
    Prod.ext (he _ _) (funext fun i => ha i _ _)
  refine ⟨r/2,by linarith,by linarith,T,eq,fun x hx i => h₂ i x (hx i),H,fun x _ => ?_⟩
  obtain ⟨g,hg,h⟩ := hh x.1
  refine ⟨g,hg,?_⟩
  rw [← eq]
  exact sub ⟨interior_subset (hf h),sub' (fun i hi => h₁ i _ h hi)⟩

end Paper5.Insert
