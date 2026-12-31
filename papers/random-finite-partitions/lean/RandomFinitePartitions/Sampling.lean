import RandomFinitePartitions.Race

/-! # Lemma 1. Combine the finite label, exponential race and approximation estimates -/

open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
noncomputable section
namespace RandomFinitePartitions
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- Each label consists of a center and a distance copy. We isolate the
unproved inputs to Lemma 1 at the level of real choices and approximate
choices. The probabilities in (4) are in the auxiliary source, at fixed
original parameter. -/
structure Races (B : Geometry E) (a b : Source) (p : a.Ω → Kernel E) (r : ℕ) (η : ℝ) where
  exactChoice : (a.Ω × b.Ω) × X → X × ℕ
  rounded : (a.Ω × b.Ω) × X → X × ℕ
  realTest : Measurable exactChoice
  test : Measurable rounded
  labels : a.Ω → X → Finset (X × ℕ)
  takes : ∀ ω t x, rounded ((ω,t),x) ∈ labels ω x
  radius : ∀ ω x l, l ∈ labels ω x → x ∈ B.W l.2 l.1
  approx : ∀ ω x, b.μ.real {t | rounded ((ω,t),x) ≠ exactChoice ((ω,t),x)} ≤ η/4
  weights : ∀ ω x y, y ∈ B.W r x →
    ∃ (F : Finset (X × ℕ)) (u v : X × ℕ → ℝ),
      (∀ i ∈ F, 0 ≤ u i) ∧ (∀ i ∈ F, 0 ≤ v i) ∧
      (∑ i ∈ F, u i = 1) ∧ (∑ i ∈ F, v i = 1) ∧
      (∑ i ∈ F, |u i-v i|) ≤ (p ω).defect x y + η/2 ∧
      ∀ i ∈ F, 0 < u i → 0 < v i →
        b.μ.real {t | exactChoice ((ω,t),x) = i ∧ exactChoice ((ω,t),y) = i} =
          (denominator F u v i)⁻¹

namespace Races
variable {B : Geometry E} {a b : Source} {p : a.Ω → Kernel E} {r : ℕ} {η : ℝ}
    (Q : Races B a b p r η)

def possible (ω : a.Ω) (x : X) :=
  ⋃ l ∈ Q.labels ω x, B.W l.2 l.1

theorem finite (ω : a.Ω) (x : X) : (Q.possible ω x).Finite :=
  (Q.labels ω x).finite_toSet.biUnion fun _ _ => B.finite _ _

theorem contained (ω : a.Ω) (t : b.Ω) (x y : X)
    (e : Q.rounded ((ω,t),x) = Q.rounded ((ω,t),y)) : y ∈ Q.possible ω x := by
  refine mem_iUnion₂.mpr ⟨_,Q.takes ω t x,?_⟩
  rw [e]
  exact Q.radius _ _ _ (Q.takes _ _ _)

variable [StandardBorelSpace X]

/-- The partition is equality of labels and has finite classes even at
exceptional outcomes. -/
def relation : Random E (a.Ω × b.Ω) where
  part s := {
    toSetoid := Setoid.ker (fun x => Q.rounded (s,x))
    test := (Q.test.comp (measurable_const.prodMk measurable_fst)).eq
      (Q.test.comp (measurable_const.prodMk measurable_snd))
    fin x := (Q.finite s.1 x).subset fun y h => Q.contained _ _ x y h }
  sub s x y e := by
    obtain ⟨l,hx,hy⟩ := mem_iUnion₂.mp (Q.contained s.1 s.2 x y e)
    exact E.trans (E.symm (B.sub _ _ _ (Q.radius _ _ _ hx))) (B.sub _ _ _ hy)
  test := (Q.test.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).eq
    (Q.test.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Once each choice has a fixed finite set of reading positions, one
finite union of those positions determines the entire cell. -/
theorem finite_bits (ω : a.Ω) (bit : b.Ω → ℕ → Bool)
    (uses : ∀ x, ∃ I : Set ℕ, I.Finite ∧ ∀ t u, (∀ i ∈ I, bit t i = bit u i) →
      Q.rounded ((ω,t),x) = Q.rounded ((ω,u),x)) (x : X) :
    ∃ I : Set ℕ, I.Finite ∧ ∀ t u, (∀ i ∈ I, bit t i = bit u i) →
      ∀ y, (Q.relation.part (ω,t)).r x y ↔ (Q.relation.part (ω,u)).r x y := by
  choose I hI ok using uses
  let S := insert x (Q.possible ω x)
  refine ⟨⋃ z ∈ S, I z, ((Q.finite _ _).insert _).biUnion (fun i _ => hI i),?_⟩
  intro t u eq y
  have same (z) (hz : z ∈ S) := ok z t u fun i hi => eq i (mem_iUnion₂.mpr ⟨z,hz,hi⟩)
  change Q.rounded ((ω,t),x) = Q.rounded ((ω,t),y) ↔
    Q.rounded ((ω,u),x) = Q.rounded ((ω,u),y)
  constructor
  · intro e
    rw [← same x (.inl rfl),← same y (.inr (Q.contained ω t x y e))]
    exact e
  · intro e
    rw [same x (.inl rfl),same y (.inr (Q.contained ω u x y e))]
    exact e

/-- The probability of cutting a tested pair is at most the sum of the
two rounding errors and the probability of an exact disagreement. -/
theorem separation (e : 0 < η) (ω : a.Ω) (x y : X) (d : y ∈ B.W r x) :
    b.μ.real {t | (ω,t) ∈ Q.relation.cut x y} ≤ phi ((p ω).defect x y) + η := by
  obtain ⟨F,u,v,pu,pv,su,sv,bound,formula⟩ := Q.weights ω x y d
  let f (z : X) (t : b.Ω) := Q.exactChoice ((ω,t),z)
  let g (z : X) (t : b.Ω) := Q.rounded ((ω,t),z)
  let bad (z) := {t | g z t ≠ f z t}
  have mf (z) : Measurable (f z) :=
    Q.realTest.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have agr := agreement F u v pu pv su sv b.μ (f x) (f y)
    (fun i _ => (measurableSet_eq_fun (mf x) measurable_const).inter
      (measurableSet_eq_fun (mf y) measurable_const)) formula
  have l := phi_add (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ((p ω).defect_nonneg x y) (half_pos e).le bound
  have sub : {t | (ω,t) ∈ Q.relation.cut x y} ⊆
      (bad x ∪ bad y) ∪ {t | f x t ≠ f y t} := by
    intro t ht
    by_contra no
    have xx : g x t = f x t := by_contra fun n => no (.inl (.inl n))
    have yy : g y t = f y t := by_contra fun n => no (.inl (.inr n))
    have xy : f x t = f y t := by_contra fun n => no (.inr n)
    exact ht (xx.trans (xy.trans yy.symm))
  have add := (measureReal_mono (μ := b.μ) sub).trans (measureReal_union_le _ _)
  have bx : b.μ.real (bad x) ≤ η/4 := Q.approx ω x
  have by' : b.μ.real (bad y) ≤ η/4 := Q.approx ω y
  linarith only [add,bx,by',measureReal_union_le (μ := b.μ) (bad x) (bad y),agr,l]

end Races

def RaceInput (B : Geometry E) :=
  ∀ (a : Source) (p : a.Ω → Kernel E),
    Measurable (fun z : a.Ω × X × X => (p z.1).p z.2.1 z.2.2) →
      ∀ r : ℕ, 0 < r → ∀ η : ℝ, 0 < η → ∃ b : Source, Nonempty (Races B a b p r η)

theorem lemma1_of_races [StandardBorelSpace X] {B : Geometry E} (h : RaceInput B) :
    ParametricSampling B := by
  intro a p m r hr η e
  obtain ⟨b,Q⟩ := h a p m r hr η e
  exact ⟨b,Q.some.relation,Q.some.separation e⟩

end RandomFinitePartitions
