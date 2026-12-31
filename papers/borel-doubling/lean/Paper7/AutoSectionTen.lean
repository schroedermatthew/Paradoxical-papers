import Paper7.AutoConditions
import Paper7.OrderRays

/-!
# Paper 7, §10. Equivalence of compression, rays, transverse orbits and list limits

The four statements refer to the same generating set. The integer step
bounds may vary between the statements, and every bound is uniform over
the entire space.
-/

open Function Set

namespace Paper7.Auto
open Paper7.Ordering Pairing

variable {G I X : Type} [Group G] [MulAction G X] [MeasurableSpace X]
    [StandardBorelSpace X] [Fintype I]

theorem Omissions.rays {s : I → G} (h : Omissions s X)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) : RayPartition s X := by
  obtain ⟨r,hr,f,hf,hi,hb,ho⟩ := h
  exact ⟨_,rays_of_omissions s hgen hg hr f hf hi hb ho⟩

/-- §10, (1)–(4), together with the finite-piece formulation. -/
theorem section10 (s : I → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    FourConditions s X :=
  four_of_forward s hs hgen hg (fun h => h.rays hgen hg)

/-- The first assertion of Theorem C with the actual finite Borel
compression pieces and a bound on graph distance along the rays. -/
theorem theoremC_rays (s : I → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    FiniteCompression G X ↔
      ∃ n : ℕ, Nonempty (Lists.Rays (Within (orbitGraph s (X := X)) n)) :=
  (section10 s hs hgen hg).2.2.2.trans (rays_metric s)

/-- The first assertion of Theorem C for a symmetric generating set
presented as a finite subset of the group. -/
theorem theoremC_rays_finset (S : Finset G) (hs : ∀ u ∈ S, u⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    FiniteCompression G X ↔
      ∃ n : ℕ, Nonempty (Lists.Rays (Within (orbitGraph (X := X) (fun i : S => i.val)) n)) :=
  theoremC_rays (fun i : S => i.val) (fun i => ⟨⟨i.val⁻¹,hs _ i.property⟩,rfl⟩)
    (generator_words S hs hgen) hg

end Paper7.Auto

