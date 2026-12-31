import Paper5.ExteriorGroveBinary
import Paper5.StageRepair
import Paper5.BinaryOne
import Paper5.UniformGraph

/-! # Proposition 15 and Theorem D (§§13–15)

The positive-period base comes from the finite flow records themselves.
The free subgroup case uses the one-layer forest of selected exterior
edges. In the other case we use the one-ended repair induction.
-/
namespace Paper5
open Paper1 Reduction

variable {G : Type} [Group G] [Countable G]

/-- Use the resulting shift as the minimal base of Proposition 13. -/
theorem Reduction.Subshift.base {k : ℕ} (s : Subshift G k) : BasePair G k := by
  obtain ⟨I,i,N,c,n,m,p,X,t,ct,a,u,f,q⟩ := s
  let _ : CompactSpace N := isCompact_iff_compactSpace.mp c.isCompact
  let _ : TopologicalSpace.MetrizableSpace N :=
    (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ N)).metrizableSpace
  exact ⟨N,inferInstance,n,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    X,t,inferInstance,inferInstance,inferInstance,inferInstance,a,u,m,f,p,q⟩

/-- Proposition 15. A minimal finite-alphabet subshift whose period
survives product with a free Cantor action. -/
theorem proposition15 (hg : ¬IsAmenable G) (k : ℕ) (hk : 0 < k) : Subshift G k := by
  have : Infinite G := Reduction.infinite hg
  by_cases ho : k = 1
  · subst k
    by_cases no : NoFree G
    · obtain ⟨I,t,N,c,n,m,p,h⟩ := PeriodOne.minimal_subshift hg
      obtain ⟨V,v,r,a,u,f,_⟩ := rational_free_charge G
      exact ⟨I,t,N,c,n,m,p,V,v,r,a,u,f,h V⟩
    obtain ⟨φ,hφ⟩ := Classical.byContradiction no
    exact ⟨Bool,inferInstance,FixedGrove.binary_one φ hφ⟩
  by_cases no : NoFree G
  · obtain ⟨S,_,models⟩ := common_graph hg no
    obtain ⟨Z,_,_,_,_,hf,hp,M,p,hi⟩ := models k hk
    obtain ⟨Y,hn,ha,hy⟩ := repair_stages G no Z hf k (by omega) hp S M p hi
    apply flow_subshift hf hi.graph.symm (Y := Y)
    refine ⟨hn,ha,fun A hA => ?_⟩
    obtain ⟨cl,q,hq⟩ := hy A hA
    exact ⟨cl,⟨_,(q (Classical.arbitrary Z)).property⟩,stage_dvd hp q hq⟩
  obtain ⟨φ,hφ⟩ := Classical.byContradiction no
  exact Exterior.free_subshift φ hφ k (by omega)

/-- Theorem D. Exact groups admit a topologically amenable choice.
The parameter zero denotes infinite period. -/
theorem theoremD (hg : ¬IsAmenable G) (k : ℕ) :
    Model G k ∧ (0 < k → Subshift G k) := by
  have : Infinite G := Reduction.infinite hg
  by_cases hz : k = 0
  · subst k
    exact ⟨infinite_model G,fun hk => (Nat.lt_irrefl _ hk).elim⟩
  have h := proposition15 hg k (Nat.pos_of_ne_zero hz)
  exact ⟨h.base.model,fun _ => h⟩

end Paper5
