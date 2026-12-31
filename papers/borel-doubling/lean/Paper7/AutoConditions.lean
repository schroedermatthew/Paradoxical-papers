import Paper7.AutoOrbitTests

/-!
# Paper 7, §10. Conditions in graph-distance notation

The finite generating alphabet may contain repetitions and moves with
fixed points. Explicit reachability in each bound excludes false distance
zero comparisons across components.
-/

noncomputable section
open Classical Function Set

namespace Paper7.Auto
open Paper7.Ordering

variable {G I X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

theorem omissions_metric (s : I → G) (hgen : ∀ g : G, ∃ l : List I, (l.map s).prod = g) :
    Omissions s X ↔ ∃ (n : ℕ) (f : X → X), Measurable f ∧ Injective f ∧
      (∀ x, Within (orbitGraph s) n x (f x)) ∧
      ∀ x, ∃ y, (orbitGraph s).Reachable x y ∧ y ∉ range f := by
  constructor
  · rintro ⟨n,_,f,hf,hi,hs,ho⟩
    refine ⟨n,f,hf,hi,fun x => within_of_steps (hs x),fun x => ?_⟩
    obtain ⟨g,hg⟩ := ho x
    exact ⟨_,(connected_iff_translate s hgen _ _).mpr ⟨g,rfl⟩,hg⟩
  · rintro ⟨n,f,hf,hi,hs,ho⟩
    refine ⟨n+1,by omega,f,hf,hi,fun x =>
      ((steps_iff_distance s _ _ _).mpr (hs x)).weaken (by omega),fun x => ?_⟩
    obtain ⟨y,hy,he⟩ := ho x
    obtain ⟨g,rfl⟩ := (connected_iff_translate s hgen _ _).mp hy
    exact ⟨g,he⟩

omit [MeasurableSpace X] in
theorem steps_relation (s : I → G) (n : ℕ) :
    Steps (Generator s (X := X)) n = Within (orbitGraph s) n :=
  funext fun x => funext fun y => propext (steps_iff_distance s n x y)

theorem rays_metric (s : I → G) : RayPartition s X ↔
    ∃ n : ℕ, Nonempty (Lists.Rays (Within (orbitGraph s (X := X)) n)) := by
  unfold RayPartition
  simp only [steps_relation]

theorem transverse_metric (s : I → G) : TransverseOrbits s X ↔
    ∃ (n : ℕ) (F : X ≃ᵐ X) (D : Set X), InfiniteOrbits F ∧ Transversal F D ∧
      ∀ x, Within (orbitGraph s) n x (F x) := by
  unfold TransverseOrbits
  simp only [steps_relation]

theorem listLimit_metric (s : I → G) : ListLimit s X ↔
    ∃ (n : ℕ) (b : ∀ k, Lists.Block (Within (orbitGraph s (X := X)) n) k),
      Lists.Stable b ∧ Lists.Bounded b := by
  unfold ListLimit
  refine exists_congr fun n => ?_
  rw [steps_relation]

/-- Package the four equivalences, with finite Borel compression included
as a separate, literal formulation of (1). -/
def FourConditions (s : I → G) (X : Type) [MulAction G X] [MeasurableSpace X] : Prop :=
  (Omissions s X ↔ RayPartition s X) ∧
  (RayPartition s X ↔ TransverseOrbits s X) ∧
  (TransverseOrbits s X ↔ ListLimit s X) ∧
  (FiniteCompression G X ↔ RayPartition s X)

theorem four_of_forward [StandardBorelSpace X] [Fintype I] (s : I → G)
    (hs : ∀ i, ∃ j, s j = (s i)⁻¹) (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x))
    (forward : Omissions s X → RayPartition s X) : FourConditions s X := by
  have a : Omissions s X ↔ RayPartition s X := ⟨forward,fun h => h.transverse.omissions⟩
  have b : RayPartition s X ↔ TransverseOrbits s X :=
    ⟨RayPartition.transverse,fun h => forward h.omissions⟩
  exact ⟨a,b,b.symm.trans rays_iff_listLimit,(compression_iff_omissions s hs hgen hg).trans a⟩

end Paper7.Auto

