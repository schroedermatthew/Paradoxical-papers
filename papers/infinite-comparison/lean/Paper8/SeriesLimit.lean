import Paper8.LayerProjected
import Paper8.TowerIndex

/-! §7.4. At limits we only need that every finite list is captured
at a previous stage. The estimate is allowed to depend on the target. -/

open Finset
open scoped Classical Pointwise
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q]

theorem subgroup_of_towers [Infinite Q] (ht : ∃ p, 0 < p ∧ Towers Q p) :
    SubgroupTowers Q := by
  intro S _
  obtain ⟨p,hp,t⟩ := (towers_finiteIndex_iff (⊤ : Subgroup Q)).mp ht
  exact ⟨⊤,p,hp,t,Set.infinite_univ.mono fun _ _ _ _ => Subgroup.mem_top _⟩

theorem SubgroupTowers.one (h : SubgroupTowers Q) :
    ∃ (H : Subgroup Q) (_ : Infinite H) (p : ℕ), 0 < p ∧ Towers H p := by
  obtain ⟨H,p,hp,t,hi⟩ := h {1} (singleton_nonempty _)
  have inf : (H : Set Q).Infinite := hi.mono (by
    intro x hx
    simpa using hx 1 (mem_singleton_self _))
  exact ⟨H,inf.to_subtype,p,hp,t⟩

namespace Series
variable [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

def Stage (V : Set X) (M : Subgroup G) : Prop :=
  Compares G V ∨ ∃ b : ℕ, Layer.OrbitSize M X b

omit [CompactSpace X] [ContinuousConstSMul G X] in
lemma start (G : Type) [Group G] [MulAction G X] (V : Set X) :
    Stage V (⊥ : Subgroup G) := by
  refine Or.inr ⟨1,?_⟩
  simpa using Layer.identity_orbits G X

theorem limit (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty)
    (B : Subgroup G) [B.Normal] (_ : B ≤ π.ker)
    (cap : ∀ T : Finset G, (∀ t ∈ T, t ∈ B) →
      ∃ M : Subgroup G, M.Normal ∧ M ≤ π.ker ∧ Stage V M ∧ ∀ t ∈ T, t ∈ M) :
    Stage V B := by
  rcases normal_orbit_dichotomy B hm with large | small
  case inr => exact Or.inr small
  left
  obtain ⟨H,inf,p,hp,tw⟩ := hq.one
  obtain ⟨C,F,hc,sub,hf⟩ := compact_return hm hv hne
  let n := F.card * ((F⁻¹ * F).card * p) + 1
  let x := hne.choose
  obtain ⟨w,hw,hi⟩ := Layer.orbit_list B x n (by rw [(large _).encard_eq]; exact le_top)
  obtain ⟨M,norm,ker,stage,mem⟩ := cap (univ.image w) (by
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact hw i)
  rcases stage with done | ⟨b,hb⟩
  · exact done
  refine Layer.large_finite π hs H hp tw hm ha hc hv sub hf x M ker hb ?_
  obtain ⟨R,hR,hr⟩ := hb x
  have inc : (univ.image fun i => w i • x) ⊆ R := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    change _ ∈ (↑R : Set X)
    rw [hR]
    exact MulAction.mem_orbit_iff.mpr ⟨⟨_,mem _ (mem_image_of_mem w (mem_univ i))⟩,rfl⟩
  have h := card_le_card inc
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,hr] at h
  exact Nat.lt_of_succ_le h

theorem finish [Nonempty X] (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty)
    (h : Stage V π.ker) : Compares G V := by
  rcases h with done | ⟨b,hb⟩
  · exact done
  exact Layer.finite_quotient π hs hq hb hm ha hv hne

end Series
end Paper8
