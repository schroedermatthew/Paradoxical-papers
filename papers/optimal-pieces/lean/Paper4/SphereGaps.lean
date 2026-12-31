import Paper4.Theorem17
import Paper4.Recurrence

/-!
# Paper 4: the covering number is infinite for the rational spheres (Section 14.2)
-/

namespace Paper4

open Metric Topology Set

variable {n : ℕ} {q : ℝ}

/-- The rational points of a sphere, as a space with an action of the rational rotations. -/
def ratSphereSpace (n : ℕ) (q : ℝ) : SubMulAction (ratRotations n) (EuclideanSpace ℝ (Fin n)) where
  carrier := ratSphere n q
  smul_mem' := fun g _ hx => (ratSphere_smul g _).2 hx

instance : IsIsometricSMul (ratRotations n) (ratSphereSpace n q) :=
  ⟨fun g => Isometry.of_dist_eq fun x y => g.1.dist_map x.1 y.1⟩

/-- **The value `c = ∞` for the rational spheres.** -/
theorem gapNumber_ratSphere (hX : (ratSphere n q).Nonempty) : gapNumber (ratRotations n) (ratSphereSpace n q) = ⊤ := by
  obtain ⟨x, hx⟩ := hX
  have h1 : TotallyBounded (univ : Set (ratSphereSpace n q)) := by
    have h2 : TotallyBounded (sphere (0 : EuclideanSpace ℝ (Fin n)) √q) := (isCompact_sphere _ _).totallyBounded
    have h3 := totallyBounded_preimage (isUniformEmbedding_subtype_val (p := (· ∈ ratSphere n q))).isUniformInducing h2
    exact h3.subset fun y _ => ratSphere_subset y.2
  exact gapNumber_eq_top (x := (⟨x, hx⟩ : ratSphereSpace n q)) fun γ => returns_of_totallyBounded h1 γ _

end Paper4
