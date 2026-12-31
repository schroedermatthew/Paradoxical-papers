import RandomFinitePartitions.Approx
import RandomFinitePartitions.Decode

/-! # §§2–4. The sampling theorem and the main results -/

open Set MeasureTheory OccasionalBounds
open scoped unitInterval Classical
noncomputable section
namespace RandomFinitePartitions.Results
open Coupling Fixed
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

theorem fair_bits (b : ℕ → Bool) (n : ℕ) :
    volume.real {u : I | ∀ i < n, Coins.bit u i = b i} = 1 / 2^n :=
  Coins.fair b n

/-- Lemma 1 with a standard Borel parameter and a fixed stream of fair bits.
The entire class at a point is determined by a finite prefix, even on
exceptional outcomes such as the endpoint of the unit interval. -/
theorem lemma1 (B : Geometry E) (a : Source) (p : a.Ω → Kernel E)
    (m : Measurable fun z : a.Ω × X × X => (p z.1).p z.2.1 z.2.2)
    (r : ℕ) {η : ℝ} (e : 0 < η) :
    ∃ J : Random E (a.Ω × I),
      (∀ ω x y, y ∈ B.W r x →
        volume.real {u | (ω,u) ∈ J.cut x y} ≤ phi ((p ω).defect x y) + η) ∧
      (∀ ω x, ∃ F : Set X, F.Finite ∧ ∀ u y, (J.part (ω,u)).r x y → y ∈ F) ∧
      ∀ ω x, ∃ n, ∀ u v, (∀ i < n, Coins.bit u i = Coins.bit v i) →
        ∀ y, (J.part (ω,u)).r x y ↔ (J.part (ω,v)).r x y := by
  obtain ⟨Q⟩ := plan B a p m r (half_pos e)
  obtain ⟨g,mg,bit,b⟩ := Coins.draw (show 0 < η/4 by positivity)
  refine ⟨Q.relation g mg,?_,fun ω x =>
    ⟨_,Q.finite ω x,fun u y => Q.contains g (ω,u) x y⟩,Q.decided g mg bit⟩
  intro ω x y w
  refine (measureReal_mono (Q.cuts g mg ω x y w)).trans ((b _ _).trans ?_)
  linarith [Q.estimate ω x y w]

theorem parametric (B : Geometry E) : ParametricSampling B := by
  intro a p m r _ η e
  obtain ⟨J,h,_⟩ := lemma1 B a p m r e
  let b : Source := { Ω := I, μ := volume }
  exact ⟨b,J,h⟩

theorem sampling (B : Geometry E) : Sampling B := (parametric B).single

theorem theoremA (B : Geometry E) (u : UniformBalls B) :
    (UAmenable B ↔ PairEstimates B) ∧ (PairEstimates B ↔ IncreasingBalls B) :=
  RandomFinitePartitions.theoremA u (sampling B)

theorem graphA {B : Geometry E} {R : X → X → Prop} (g : GraphBalls B R) :
    (StrictEdges E R ↔ EdgeEstimates E R) ∧ (EdgeEstimates E R ↔ IncreasingBalls B) :=
  graph_theoremA g (sampling B)

theorem theoremB [Nonempty X] (B : Geometry E) (r S D : ℕ) (hr : 0 < r) (h : UAmenable B) :
    opt (BorelRows B r S) = opt (Rows B r S univ) ∧
    opt (Rows B r S univ) = sSup (values (Rows B r S)) ∧
    opt (GlobalParts B r D) = sSup (values (LocalParts B r D)) :=
  Fixed.theoremB B r S D hr (sampling B) h

theorem corollary2 [Nonempty X] {B : Geometry E} {R : X → X → Prop} (g : GraphBalls B R) :
    UniformAmenable B ↔ StrictEdges E R ∧ PropertyA B :=
  Fixed.corollary2 B g (sampling B)

theorem proposition4 (B : Geometry E) : Amenable E ↔ FreeStages E :=
  RandomFinitePartitions.proposition4 B (sampling B)

theorem theoremC (B : Geometry E) :
    (JoinedStages E ↔ Amenable E ∧ AllBounds E) ∧
    ((Amenable E ∧ AllBounds E) ↔ OneBound B) :=
  RandomFinitePartitions.theoremC B (parametric B)

#print axioms lemma1
#print axioms theoremA
#print axioms graphA
#print axioms theoremB
#print axioms corollary2
#print axioms proposition4
#print axioms theoremC

end RandomFinitePartitions.Results
