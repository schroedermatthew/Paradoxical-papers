import Paper9.DimFinish

/-! Retain the actual motions used in the proof of Lemma 25.
They fix the stratum label, and for each larger label one finite
set of motions suffices for all the eventual values. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed.Strata

variable {G X S : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [PartialOrder S] [MulAction G S] [Countable S] (p : Strata G X S)
    [ZeroDimensionalSpace X] [SecondCountableTopology X] [T2Space X] [ContinuousConstSMul G X]

theorem exact_maps (H : S) (q : p.Cover H) :
    ∃ s : ℕ → X → X, (∀ n, Continuous (s n)) ∧
      (∀ n, ∃ D : Finset G, (∀ g ∈ D, g • H = H) ∧ ∀ x, ∃ g ∈ D, g • x = s n x) ∧
      (∀ x y, p.label x = H → p.label y = H → Orbit G x y →
        ∀ᶠ n in atTop, s n x = s n y) ∧
      ∀ K : S, H < K → ∃ Δ : Finset G, (∀ g ∈ Δ, g • H = H) ∧
        ∀ x, p.label x = K → ∃ g ∈ Δ, ∀ᶠ n in atTop, s n x = g • x := by
  obtain ⟨w⟩ := makeWindow q.toLists (p.zone H) (p.zone_open H) (p.subset_zone H)
  let d := digits X
  choose s cs sel using fun m => d.select (q.fold w m) (q.fold_lc w m)
    (fun g x => g • x) continuous_const_smul (q.fold_ne w m)
  refine ⟨s,cs,?_,?_,?_⟩
  · intro m
    refine ⟨q.R.biUnion fun r => (Window.available q.toLists m).image (· * r),?_,?_⟩
    · intro g hg
      obtain ⟨r,hr,j⟩ := mem_biUnion.mp hg
      obtain ⟨u,hu,rfl⟩ := mem_image.mp j
      rw [mul_smul,q.fixes r hr,q.fixes_available _ _ hu]
    intro x
    obtain ⟨g,hg,e⟩ := (sel m x).1
    exact ⟨g,q.fold_sub w _ _ hg,e⟩
  · intro x y a b o
    exact (q.same w x y a b o).mono fun n e => d.unique (sel n x) (sel n y) e
  intro K lt
  refine ⟨q.possibles K,q.fixes_possibles K,?_⟩
  intro x e
  subst K
  obtain ⟨F,sub,he⟩ := q.frozen w x lt
  obtain ⟨j,hj⟩ := he.exists
  obtain ⟨g,hg,u⟩ := (sel j x).1
  refine ⟨g,sub (hj ▸ hg),he.mono fun n hn => ?_⟩
  exact (d.unique (sel n x) (sel j x) (by rw [hn,hj])).trans u.symm

end Paper9.Embed.Strata
