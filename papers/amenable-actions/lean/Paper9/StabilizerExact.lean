import Paper9.StabilizerExactMaps

/-! Lemma 25, retaining finite sets of actual motions. Every map's
whole range of motions stays in the normalizer times L. On each
larger stabilizer stratum one finite set works for every point,
even though the time at which motion stabilizes can depend on it. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9
open Embed

variable {P L X : Type} [Group P] [Group L] [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [MulAction (P × L) X] [ContinuousConstSMul (P × L) X]

namespace Embed

theorem exact_stratum (H : Subgroup P) (rigid : Rigid P)
    (count : (Set.range (firstStabilizer P L (X := X))).Countable)
    (works : Works (Residue H) L) :
    ∃ s : ℕ → X → X, (∀ n, Continuous (s n)) ∧
      (∀ n, ∃ D : Finset (P × L), (∀ g ∈ D, g.1 ∈ Norm H) ∧
        ∀ x, ∃ g ∈ D, g • x = s n x) ∧
      (∀ x y, firstStabilizer P L x = H → firstStabilizer P L y = H →
        Orbit (P × L) x y → ∀ᶠ n in atTop, s n x = s n y) ∧
      ∀ K : Subgroup P, H < K → ∃ Δ : Finset (P × L), (∀ g ∈ Δ, g.1 ∈ Norm H) ∧
        ∀ x, firstStabilizer P L x = K → ∃ g ∈ Δ, ∀ᶠ n in atTop, s n x = g • x := by
  by_cases h : H ∈ Occurring P L X
  · let T : ↥(Occurring P L X) := ⟨H,h⟩
    let p := Occurring.strata P L X rigid
    have : Countable (↥(Occurring P L X)) := (count.insert ⊥).to_subtype
    obtain ⟨q⟩ := Occurring.cover rigid T works
    obtain ⟨s,c,b,a,f⟩ := p.exact_maps T q
    refine ⟨s,c,?_,?_,?_⟩
    · intro n
      obtain ⟨D,fix,m⟩ := b n
      exact ⟨D,fun g hg => (Occurring.fixes T g).mp (fix g hg),m⟩
    · exact fun x y i j => a x y (Subtype.ext i) (Subtype.ext j)
    intro K lt
    by_cases k : K ∈ Occurring P L X
    · obtain ⟨Δ,fix,m⟩ := f ⟨K,k⟩ lt
      exact ⟨Δ,fun g hg => (Occurring.fixes T g).mp (fix g hg),
        fun x e => m x (Subtype.ext e)⟩
    exact ⟨∅,fun g m => (notMem_empty _ m).elim,
      fun x e => (k (Set.mem_insert_iff.mpr (.inr ⟨x,e⟩))).elim⟩
  refine ⟨fun _ => id,fun _ => continuous_id,?_,?_,?_⟩
  · exact fun _ => ⟨{1},fun g m => by rw [mem_singleton.mp m]; exact (Norm H).one_mem,
      fun x => ⟨1,mem_singleton_self _,one_smul _ _⟩⟩
  · exact fun x _ e => (h (Set.mem_insert_iff.mpr (.inr ⟨x,e⟩))).elim
  exact fun _ _ => ⟨{1},fun g m => by rw [mem_singleton.mp m]; exact (Norm H).one_mem,
    fun x _ => ⟨1,mem_singleton_self _,Eventually.of_forall fun _ => (one_smul _ _).symm⟩⟩

end Embed

end Paper9
