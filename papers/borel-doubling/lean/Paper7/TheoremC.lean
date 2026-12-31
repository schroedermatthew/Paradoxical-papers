import Paper7.ShortRadius
import Paper7.Geodesic
import Paper7.AutoSectionTen
import Paper7.TreeDivision
import Paper7.PatchTheorem
import Paper7.UniversalTrees

/-! # Theorem C. Rays, the two test spaces, and the universal question -/

open Function Set Paper7.Threshold Paper2.Rooted Paper2.Marks
open Paper7.Arrays.Example (Γ T)
namespace Paper7
namespace TreeGame
open Fine.Geodesic

/-- Density for all injections specified by a finite set of possible moves. -/
def DenseInjections (n : ℕ) (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y]
    [MulAction (Γ n) Y] : Prop :=
  ∀ f : Y → Y, Measurable f → Injective f → ∀ S : Finset (Γ n),
    (∀ x, ∃ g ∈ S, g • x = f x) → DenseRange f

/-- The crossing is on an actual tree, with the same lifted endpoints. -/
def Opposed (n : ℕ) : Prop :=
  ∀ (r : ℕ) (f : X n → X n), Within n r f → ∀ s : Fine.Choice n r f,
    ∃ (x : X n) (i : Palette n) (u w : Vertex x),
      let L := tree x
      L.Connected ∧ L.Unique ∧ Injective (s.lifted L) ∧ (∀ y, s.Minimal L y) ∧
      (star x).has i ∧ origin x ≠ L.next i (origin x) ∧ u ≠ w ∧
      s.Crosses L i (origin x) u ∧ s.Crosses L i (L.next i (origin x)) w

def Tests (n : ℕ) : Prop :=
  (3 ≤ least n (X n) ∧ least n (X n) ≤ least n (T n) ∧
    least n (T n) ≤ 2 * least n (X n) ∧ (3 ≤ n → 4 ≤ least n (X n))) ∧
  DenseInjections n (X n) ∧ DenseInjections n (T n) ∧ Opposed n

theorem tests (n : ℕ) (hn : 2 ≤ n) : Tests n := by
  let : NeZero n := ⟨by omega⟩
  exact ⟨theoremC_radii hn,dense_image_of_moves hn,Patch.array_dense_image hn,
    fun _ _ h s => s.geodesic_opposition hn h⟩

end TreeGame
open Paper7.Ordering Pairing

theorem theoremC :
    (∀ (G Y : Type) [Group G] [MulAction G Y] [MeasurableSpace Y] [StandardBorelSpace Y]
      (S : Finset G), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      (∀ g : G, Measurable (fun y : Y => g • y)) →
      (Auto.FiniteCompression G Y ↔
        ∃ k : ℕ, Nonempty (Lists.Rays (Auto.Within (orbitGraph (X := Y) (fun i : S => i.val)) k)))) ∧
    (∀ n : ℕ, 2 ≤ n → TreeGame.Tests n) ∧
    (Auto.UniversalCompression ↔ Auto.TreeTest) := by
  refine ⟨?_,TreeGame.tests,Auto.universal_iff_trees⟩
  intro G Y _ _ _ _ S hs gen hg
  exact Auto.theoremC_rays_finset S hs gen hg

end Paper7
