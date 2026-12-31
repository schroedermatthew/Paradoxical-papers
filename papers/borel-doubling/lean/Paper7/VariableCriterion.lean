import Paper7.VariableLists
import Paper7.AutoSectionTen

/-!
# Paper 7, §10.2. The weaker compression criterion

We prove both forms, using one finite list of group moves or one uniform
bound on graph distance. The finite list and the bound are independent of k.
The hypothesis about initial points concerns a single vertex per component,
chosen before the quantifier "infinitely often".
-/

open Function Filter Set
namespace Paper7.Lists

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]
  {R : X → X → Prop} {S : Finset G}

/-- The limit is implemented by pieces from the very same finite set S. -/
theorem Variable.compression [MeasurableEq X] {b : ∀ k, Variable R k}
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (allowed : ∀ x y, R x y → Allowed S x y)
    (hs : Stabilizes b)
    (ho : ∀ x : X, ∃ g : G, ∃ᶠ k in atTop, (b k).pos (g • x) = 0) :
    ∃ w : X → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
      (∀ x, w x ∈ S) ∧ Injective (fun x => w x • x) ∧
      ∀ x, ∃ g : G, g • x ∉ range (fun y => w y • y) := by
  have fin (x : X) : {y | R y x}.Finite := by
    apply (S.finite_toSet.image (fun g => g⁻¹ • x)).subset
    intro y hy
    obtain ⟨g,hg',he⟩ := allowed y x hy
    exact ⟨g,hg',by simp only [← he,inv_smul_smul]⟩
  obtain ⟨f,hm,hi,step,he⟩ := hs.limit
  obtain ⟨w,hw,hb,ha,hv⟩ := first_move hg hm (fun x => allowed _ _ (step x))
  refine ⟨w,hw,hb,ha,?_⟩
  rw [show (fun x => w x • x) = f from funext hv]
  refine ⟨hi,fun x => ?_⟩
  obtain ⟨g,h⟩ := ho x
  exact ⟨g,(frequently_iff he _ (fin _)).mp h⟩

/-- The same rays, now with explicit group moves as their step relation. -/
def Rays.finiteMoves (r : Rays R) (allowed : ∀ x y, R x y → Allowed S x y) :
    Rays (Allowed (X := X) S) where
  next := r.next
  borel := r.borel
  inj := r.inj
  step x := allowed _ _ (r.step x)
  height := r.height
  measurable_height := r.measurable_height
  rise := r.rise
  prev := r.prev

theorem Rays.frequent (r : Rays R) (allowed : ∀ x y, R x y → Allowed S x y) :
    ∀ x : X, ∃ g : G, ∃ᶠ k in atTop, (r.variable k).pos (g • x) = 0 := by
  intro x
  obtain ⟨g,hg⟩ := (r.finiteMoves allowed).omits x
  exact ⟨g,(Eventually.of_forall (r.root_first hg)).frequently⟩

end Paper7.Lists

namespace Paper7.Auto
open Paper7.Lists Paper7.Ordering

variable {G I X : Type} [Group G] [MulAction G X] [Fintype I]

theorem finite_ball_moves (s : I → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹) (d : ℕ) :
    ∃ S : Finset G, ∀ x y : X, Within (orbitGraph s) d x y → Allowed S x y := by
  classical
  let val := fun w : BoundedWord I d => (w.letters.map s).prod
  refine ⟨(finite_range val).toFinset,fun x y hxy => ?_⟩
  obtain ⟨w,hw,he⟩ := steps_word s hs ((steps_iff_distance s _ _ _).mpr hxy)
  exact ⟨_,(finite_range val).mem_toFinset.mpr ⟨(⟨w,hw⟩ : BoundedWord I d),rfl⟩,he⟩

variable [MeasurableSpace X] [StandardBorelSpace X]

/-- §10.2 in finite group moves. Every list at stage k has at least k
entries. No uniform bound on the position of a given vertex is assumed. -/
theorem variable_moves (s : I → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    FiniteCompression G X ↔
      ∃ (S : Finset G) (b : ∀ k, Variable (Allowed (X := X) S) k),
        Variable.Stabilizes b ∧
          ∀ x : X, ∃ g : G, ∃ᶠ k in atTop, (b k).pos (g • x) = 0 := by
  constructor
  · intro hc
    obtain ⟨d,⟨r⟩⟩ := (theoremC_rays s hs hgen hg).mp hc
    obtain ⟨S,ha⟩ := finite_ball_moves (X := X) s hs d
    let a := r.finiteMoves ha
    exact ⟨S,a.variable,a.variable_stable,a.frequent (S := S) (fun _ _ h => h)⟩
  · rintro ⟨S,b,hb,ho⟩
    obtain ⟨w,hw,hm,_,hi,h⟩ := Variable.compression hg (S := S) (fun _ _ h => h) hb ho
    exact ⟨w,hw,hm,hi,h⟩

/-- §10.2 in the original graph-distance and connected-component language. -/
theorem variable_metric (s : I → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    FiniteCompression G X ↔
      ∃ (d : ℕ) (b : ∀ k, Variable (Within (orbitGraph s (X := X)) d) k),
        Variable.Stabilizes b ∧
          ∀ x, ∃ y, (orbitGraph s).Reachable x y ∧ ∃ᶠ k in atTop, (b k).pos y = 0 := by
  constructor
  · intro hc
    obtain ⟨d,⟨r⟩⟩ := (theoremC_rays s hs hgen hg).mp hc
    obtain ⟨_,ha⟩ := finite_ball_moves (X := X) s hs d
    refine ⟨d,r.variable,r.variable_stable,fun x => ?_⟩
    obtain ⟨g,hg'⟩ := r.frequent ha x
    exact ⟨_,(connected_iff_translate s hgen _ _).mpr ⟨g,rfl⟩,hg'⟩
  · rintro ⟨d,b,hb,ho⟩
    obtain ⟨_,ha⟩ := finite_ball_moves (X := X) s hs d
    have hc (x : X) : ∃ g : G, ∃ᶠ k in atTop, (b k).pos (g • x) = 0 := by
      obtain ⟨y,hy,he⟩ := ho x
      obtain ⟨g,rfl⟩ := (connected_iff_translate s hgen _ _).mp hy
      exact ⟨g,he⟩
    obtain ⟨w,hw,hm,_,hi,h⟩ := Variable.compression hg ha hb hc
    exact ⟨w,hw,hm,hi,h⟩

/-- Specialization to a symmetric generating subset, including fixed
points, repeated edges and the possibility of an empty space. -/
theorem variable_finset (S : Finset G) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    FiniteCompression G X ↔
      ∃ (d : ℕ) (b : ∀ k, Variable
        (Within (orbitGraph (X := X) (fun i : S => i.val)) d) k),
        Variable.Stabilizes b ∧
          ∀ x, ∃ y, (orbitGraph (fun i : S => i.val)).Reachable x y ∧
            ∃ᶠ k in atTop, (b k).pos y = 0 :=
  variable_metric (fun i : S => i.val) (fun i => ⟨⟨_,hs _ i.property⟩,rfl⟩)
    (Pairing.generator_words S hs hgen) hg

/-- The weak and strong formulations of §10.2 are equivalent as existence
statements. They need not use the same partitions or step bound. -/
theorem listLimit_iff_variable (s : I → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    ListLimit s X ↔
      ∃ (S : Finset G) (b : ∀ k, Variable (Allowed (X := X) S) k),
        Variable.Stabilizes b ∧
          ∀ x : X, ∃ g : G, ∃ᶠ k in atTop, (b k).pos (g • x) = 0 :=
  rays_iff_listLimit.symm.trans
    ((section10 s hs hgen hg).2.2.2.symm.trans (variable_moves s hs hgen hg))

end Paper7.Auto
