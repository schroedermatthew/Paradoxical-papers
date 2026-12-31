import Paper8.LayerSuccessor
import Paper8.AbelianConjugation

/-! §7.1. Lemma 5 supplies the uniform bound before the number and
positions of the shifts have been chosen. The quotient form also covers
an abelian layer above a subgroup with finite orbits. -/

open Finset TensorProduct
open scoped Classical Pointwise IsMulCommutative
namespace Paper8
variable {G R Q X : Type} [Group G] [Group R] [Group Q]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Finite conjugation orbits of torsion elements for every finitely
generated subgroup, specified by a finite generating set. -/
def TorsionOrbits (A : Subgroup R) : Prop :=
  ∀ S : Finset R, ∀ x ∈ A, IsOfFinOrder x →
    (Set.range fun g : Subgroup.closure (S : Set R) => g.val * x * g.val⁻¹).Finite

/-- Proposition 6 over a finite-orbit normal subgroup. -/
theorem proposition6_over (ρ : G →* R) (hρ : Function.Surjective ρ)
    (ψ : R →* Q) (hs : Function.Surjective ψ)
    (H : Subgroup Q) [Infinite H] {p : ℕ} (hp : 0 < p) (tw : Towers H p)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {m : ℕ} (base : Layer.OrbitSize ρ.ker X m)
    (A : Subgroup R) [A.Normal] [IsMulCommutative A]
    [FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive A)] (ker : A ≤ ψ.ker)
    (tor : TorsionOrbits A)
    (large : ∀ x : X, (MulAction.orbit (A.comap ρ) x).Infinite)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  obtain ⟨C,F,hc,sub,hf⟩ := compact_return hm hv hne
  obtain ⟨J,_,bound⟩ := lemma5_conjugation A ((F⁻¹ * F).image ρ) (tor _)
  exact Layer.successor ρ hρ ψ hs H hp tw hm ha hc hv sub hf base A ker large
    hne.choose (J := J) bound

theorem Layer.identity_orbits (G X : Type) [Group G] [MulAction G X] :
    Layer.OrbitSize (MonoidHom.id G).ker X 1 := by
  intro x
  refine ⟨{x},?_,card_singleton _⟩
  ext y
  rw [coe_singleton,Set.mem_singleton_iff,MulAction.mem_orbit_iff]
  constructor
  · rintro rfl
    exact ⟨1,one_smul _ _⟩
  · rintro ⟨g,rfl⟩
    change g.val • x = x
    rw [show g.val = 1 from g.property,one_smul]

/-- Proposition 6. A single infinite subgroup of the quotient with
towers suffices when the abelian layer has infinite orbits. -/
theorem proposition6 (π : G →* Q) (hs : Function.Surjective π)
    (H : Subgroup Q) [Infinite H] {p : ℕ} (hp : 0 < p) (tw : Towers H p)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    [FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive A)] (ker : A ≤ π.ker)
    (tor : TorsionOrbits A) (large : ∀ x : X, (MulAction.orbit A x).Infinite)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V :=
  proposition6_over (MonoidHom.id G) Function.surjective_id π hs H hp tw hm ha
    (Layer.identity_orbits G X) A ker tor large hv hne

end Paper8
