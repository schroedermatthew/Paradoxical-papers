import Paper7.BandRays
import Paper7.UniversalTrees

/-! # Paper 7, §12. Theorem 2 on both test spaces

No probabilistic law occurs among the hypotheses. The reduced words in
the rooted assertion form simple rays in one physical tree. -/

open Paper7.Threshold Paper7.Barrier Function Set MeasureTheory
open Paper7.Arrays.Example (Γ T)
namespace Paper7.TreeGame
open scoped Port
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {L : InteriorLaw (Palette n) μ} {d : X n → ℕ} {K : ℕ}

/-- Use the child going one unit up or down according to the adjusted profile. -/
theorem physical_from_root (I : Interior L turn d K) (hd : GraphDistance turn d)
    (inc : ∀ x b, I.child x b ∈ (star (I.pt x)).inc)
    (x : Ω) (hx : L.Safe x) (hw : I.word x = []) (a : ℕ → ℕ) (ha : Profile a) :
    ∃ c : ℕ → Palette n, Injective (prefixPath c) ∧ ∀ j,
      let y := (prefixPath c j).foldr turn (I.pt x)
      Paper2.Rooted.Path turn (I.pt x) (prefixPath c j) ∧ c j ∈ (star y).inc ∧
        a j + 1 ≤ d y ∧ d y ≤ a j + (K+2) := by
  let y := fun j => I.pt (I.follow x a j)
  let c := fun j => I.child (I.follow x a j) (decide (parityLift a j < parityLift a (j+1)))
  have act (j) : turn (c j) (y j) = y (j+1) := (I.projects _ _).symm
  have present (j) : c j ∈ (star (y j)).inc := inc _ _
  obtain ⟨hi,path⟩ := lift_profile y c present act
  refine ⟨c,hi,fun j => ?_⟩
  have eq : (prefixPath c j).foldr turn (I.pt x) = y j := (path j).2
  dsimp only
  rw [eq]
  exact ⟨(path j).1,present j,I.bounds hd hx hw ha j⟩

/-- The rooted conclusion in physical words. The starting root and
constant are chosen before the profile. -/
theorem theorem2_tree (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x)
    (hit : ∀ x, ∃ g : Γ n, g • x ∉ range f) :
    ∃ B, PhysicalTracks (complete_of_hits (A := (range f)ᶜ) hit).dist B := by
  let : NeZero n := ⟨by omega⟩
  have h := complete_of_hits (A := (range f)ᶜ) hit
  obtain ⟨K,μ,hμ,L,I,_,inc⟩ := sampled hn f hf hi S move h
  obtain ⟨x,hx,h0⟩ := I.empty_type
  exact ⟨K+2,I.pt x,physical_from_root I h.distance inc x hx h0⟩

/-- Theorem 2 including the transfer to arrays. Here the bound d on the
moves of F is arbitrary. The resulting additive constant can depend on F. -/
theorem theorem2 (hn : 2 ≤ n) (d : ℕ) :
    (∀ (F : X n → X n) (a : Within n d F), ∃ K, Tracks (move n) a.complete.dist K) ∧
    (∀ (F : T n → T n) (a : Within n d F), ∃ K, Tracks (move n) a.complete.dist K) := by
  let : NeZero n := ⟨by omega⟩
  exact distance_both hn (stationary_interiors hn) d

end Paper7.TreeGame
