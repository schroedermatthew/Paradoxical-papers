import Paper5.MinimalPeriods
import Paper1.Tarski

/-!
# Corollary for arbitrary nonamenable subgroups

The one-ended construction is already used in the proof of D. Once
D has been proved independently for every ambient group, there is a
shorter way to recover the general subgroup statement. The diagonal
and the first projection force equality of periods.
-/
namespace Paper5
open Paper1 Reduction

variable {G : Type} [Group G] [Countable G]

theorem nonamenable_of_subgroup (H : Subgroup G) (hH : ¬IsAmenable H) : ¬IsAmenable G := by
  rintro ⟨μ,hμ,hg⟩
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : ContinuousConstSMul H G := ⟨fun _ => continuous_of_discreteTopology⟩
  have hf : IsFreeAction H G := by
    intro h x he
    exact Subtype.ext (mul_right_cancel (show h.val*x = 1*x from he.trans (one_mul x).symm))
  obtain ⟨S,_,_,hx⟩ := corollary82_nonamenable hH (le_refl 2)
  obtain ⟨P,hp,_⟩ := hx G hf
  apply hp.not_hasInvariantProb (by rw [Fintype.card_fin]) (𝒜 := Set.univ) trivial
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)
  exact ⟨μ,hμ,fun h => hg h.val⟩

/-- Corollary for nonamenable subgroups, including infinite period. -/
theorem proposition15_subgroup (H : Subgroup G) (hH : ¬IsAmenable H) (k : ℕ) : BasePair G k := by
  obtain ⟨X,t,c,a,u,hf,hm,hp,_⟩ := (theoremD (nonamenable_of_subgroup H hH) k).1
  have h : period G (X × X) = period G X := Nat.dvd_antisymm
    (period_dvd_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl))
    (period_dvd_of_map ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩ (fun _ _ => rfl))
  exact ⟨X,t,inferInstance,inferInstance,inferInstance,inferInstance,a,u,
    X,t,inferInstance,inferInstance,inferInstance,inferInstance,a,u,hm,hf,hp,h.trans hp⟩

end Paper5
