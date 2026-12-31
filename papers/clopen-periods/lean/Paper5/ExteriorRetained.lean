import Paper5.ExteriorBlank
import Paper5.ReductionConclusion

/-!
# From placed finite holes to the free-subgroup input of Theorem D

Placement controls recurrence, clopen membership, the spare boundary
estimate, and the prescriptions on edges touching holes. No exterior
completion or lower period estimate is assumed in the placement input.
-/

namespace Paper5.Exterior
open Reduction

variable (G : Type) [Group G]

def Placement : Prop :=
  ∀ (φ : FreeGroup Bool →* G) (inj : Function.Injective φ) (k : ℕ), 2 ≤ k →
    let d := basis φ inj k
    ∃ Y : Set (Stage d.S k 1), Y.Nonempty ∧ Advances Y ∧
      ∀ A ∈ Y, IsClosed (A : Set (Space d.S k 1)) ∧
        (A : Set (Space d.S k 1)) ⊆ (binary d : Set (Space d.S k 1)) ∧
        ∃ F : Family d (ColorSpace G), F.accepted A

variable {G} [Countable G] [Infinite G]

/-- The stages established in §13 are binary, even before passage to
the minimal subsystem. Each one admits the map of §13.3. -/
theorem retained_binary (place : Placement G) (φ : FreeGroup Bool →* G)
    (inj : Function.Injective φ) (k : ℕ) (hk : 2 ≤ k) :
    let d := basis φ inj k
    ∃ Y : Set (Stage d.S k 1), Retains (ColorSpace G) Y ∧
      ∀ A ∈ Y, (A : Set (Space d.S k 1)) ⊆ (binary d : Set (Space d.S k 1)) := by
  obtain ⟨Y,hn,adv,hy⟩ := place φ inj k hk
  refine ⟨Y,⟨hn,adv,fun A h => ?_⟩,fun A h => (hy A h).2.1⟩
  obtain ⟨cl,_,F,ok⟩ := hy A h
  exact ⟨cl,F.stage ok⟩

theorem freeStages (place : Placement G) : FreeStages G := by
  intro φ inj k hk
  let d := basis φ inj k
  obtain ⟨Y,h,_⟩ := retained_binary place φ inj k hk
  have : Nonempty (ColorSpace G) := (ColorSpace.universal G).1
  exact ⟨ColorSpace G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,d.S,1,Y,ColorSpace.free,d.symm,h⟩

end Paper5.Exterior
