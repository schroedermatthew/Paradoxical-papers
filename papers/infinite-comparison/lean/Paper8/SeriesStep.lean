import Paper8.SeriesLimit
import Paper8.LayerConjugation
import Paper8.LayerFour

/-! §7.4. The successor step in the two forms of Theorem 7. Each
hypothesis is imposed on the actual quotient by the previous term. -/

open TensorProduct
open scoped IsMulCommutative
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q]

/-- The two alternatives in the first form of Theorem 7. -/
def FirstStep (π : G →* Q) (M B : Subgroup G) : Prop :=
  ∀ [_n : M.Normal] [nb : B.Normal] (h : M ≤ π.ker),
    let ρ := QuotientGroup.mk' M
    let ψ := QuotientGroup.lift M π h
    let A := B.map ρ
    letI : A.Normal := nb.map ρ (QuotientGroup.mk'_surjective _)
    FiniteConjugation ψ A ∨ ∃ _ : IsMulCommutative A, DirectionCondition ψ A

/-- The factors in the second form of Theorem 7. -/
def RankStep (M B : Subgroup G) : Prop :=
  ∀ [_n : M.Normal], ∃ _ : IsMulCommutative (B.map (QuotientGroup.mk' M)),
    FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive (B.map (QuotientGroup.mk' M))) ∧
    TorsionOrbits (B.map (QuotientGroup.mk' M))

namespace Series
variable [MetricSpace X] [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]

def Advances (N : Subgroup G) (P : Subgroup G → Subgroup G → Prop) (V : Set X) : Prop :=
  ∀ (M B : Subgroup G) [M.Normal] [B.Normal],
    M ≤ B → B ≤ N → P M B → Stage V M → Stage V B

omit [Nonempty X] in
theorem rank_step (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) :
    Advances π.ker RankStep V := by
  intro M B n nb le sub cond prev
  rcases prev with done | ⟨b,hb⟩
  · exact Or.inl done
  rcases normal_orbit_dichotomy B hm with large | small
  case inr => exact Or.inr small
  left
  let ρ := QuotientGroup.mk' M
  have onto : Function.Surjective ρ := QuotientGroup.mk'_surjective _
  have ker : ρ.ker = M := QuotientGroup.ker_mk' _
  let ψ := QuotientGroup.lift M π (le.trans sub)
  have surj : Function.Surjective ψ := by
    intro q
    obtain ⟨g,rfl⟩ := hs q
    exact ⟨ρ g,rfl⟩
  let A := B.map ρ
  let : A.Normal := nb.map ρ onto
  have sub' : A ≤ ψ.ker := by
    rintro _ ⟨g,hg,rfl⟩
    exact sub hg
  have eq : A.comap ρ = B := Subgroup.comap_map_eq_self (ker.le.trans le)
  have base : Layer.OrbitSize ρ.ker X b := ker.symm ▸ hb
  obtain ⟨H,inf,p,hp,tw⟩ := hq.one
  obtain ⟨comm,rank,tor⟩ := @cond n
  refine proposition6_over ρ onto ψ surj H hp tw hm ha base A sub' tor ?_ hv hne
  rw [eq]
  exact large

theorem first_step [Infinite Q] [Countable G] (π : G →* Q) (hs : Function.Surjective π)
    (ht : ∃ p, 0 < p ∧ Towers Q p) (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) :
    Advances π.ker (FirstStep π) V := by
  intro M B n nb le sub cond prev
  rcases prev with done | ⟨b,hb⟩
  · exact Or.inl done
  rcases normal_orbit_dichotomy B hm with large | small
  case inr => exact Or.inr small
  left
  let ρ := QuotientGroup.mk' M
  have onto : Function.Surjective ρ := QuotientGroup.mk'_surjective _
  have ker : ρ.ker = M := QuotientGroup.ker_mk' _
  let ψ := QuotientGroup.lift M π (le.trans sub)
  have surj : Function.Surjective ψ := by
    intro q
    obtain ⟨g,rfl⟩ := hs q
    exact ⟨ρ g,rfl⟩
  let A := B.map ρ
  let : A.Normal := nb.map ρ onto
  have sub' : A ≤ ψ.ker := by
    rintro _ ⟨g,hg,rfl⟩
    exact sub hg
  have eq : A.comap ρ = B := Subgroup.comap_map_eq_self (ker.le.trans le)
  have base : Layer.OrbitSize ρ.ker X b := ker.symm ▸ hb
  have horb : ∀ x : X, (MulAction.orbit (A.comap ρ) x).Infinite := by rw [eq]; exact large
  rcases @cond n nb (le.trans sub) with conj | ⟨comm,dir⟩
  · exact lemma3_over ρ onto ψ surj base A sub' conj horb hm ha ht hv hne
  · exact lemma4_over ρ onto ψ surj base A sub' dir horb hm ha ht hv hne

end Series
end Paper8
