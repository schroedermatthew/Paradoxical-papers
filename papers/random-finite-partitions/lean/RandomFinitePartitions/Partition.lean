import OccasionalBounds.Enumeration
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # §§1–2. Jointly Borel random finite relations and their tail intersections -/

noncomputable section
open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
namespace RandomFinitePartitions
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

structure Random (E : Setoid X) (Ω : Type) [MeasurableSpace Ω] where
  part : Ω → OccasionalBounds.Part X
  sub : ∀ ω x y, (part ω).r x y → E.r x y
  test : Measurable (fun z : Ω × X × X => (part z.1).r z.2.1 z.2.2)

namespace Random
variable (J : Random E Ω)

def cut (x y : X) := {ω | ¬ (J.part ω).r x y}

theorem cut_measurable (x y : X) : MeasurableSet (J.cut x y) :=
  (J.test.comp (measurable_id.prodMk (measurable_const (a := (x,y))))).not.setOf

def miss (B : Geometry E) (r : ℕ) (x : X) := {ω | ∃ y ∈ B.W r x, ω ∈ J.cut x y}

theorem miss_measurable (B : Geometry E) (r : ℕ) (x : X) : MeasurableSet (J.miss B r x) := by
  have e : J.miss B r x = ⋃ y ∈ B.W r x, J.cut x y := by ext; simp [miss]
  rw [e]
  exact MeasurableSet.biUnion (B.finite r x).countable fun y _ => J.cut_measurable x y

def sep (μ : Measure Ω) (x y : X) := μ.real (J.cut x y)

/-- A separation estimate on every pair in the ball gives the ball estimate. -/
theorem ball_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Geometry E)
    (r : ℕ) (x : X) {ε : ℝ} (e : ∀ y ∈ B.W r x, J.sep μ x y ≤ ε) :
    μ.real (J.miss B r x) ≤ (B.W r x).ncard * ε := by
  let s := (B.finite r x).toFinset
  have hs (y) : y ∈ s ↔ y ∈ B.W r x := Set.Finite.mem_toFinset _
  have eq : J.miss B r x = ⋃ y ∈ s, J.cut x y := by
    ext ω
    simp [miss,hs]
  rw [eq]
  refine (measureReal_biUnion_finset_le s (J.cut x)).trans ?_
  refine (Finset.sum_le_sum (fun y hy => e y ((hs y).mp hy))).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,s,Set.ncard_eq_toFinset_card _ (B.finite r x)]
  exact le_rfl

def pull {Λ : Type} [MeasurableSpace Λ] {f : Λ → Ω} (m : Measurable f) : Random E Λ where
  part ω := J.part (f ω)
  sub ω := J.sub (f ω)
  test := J.test.comp ((m.comp measurable_fst).prodMk measurable_snd)

end Random

def Increasing (J : ℕ → Random E Ω) :=
  ∀ n m, n ≤ m → ∀ ω x y, ((J n).part ω).r x y → ((J m).part ω).r x y

def Vanishing (μ : Measure Ω) (J : ℕ → Random E Ω) :=
  ∀ x y, E.r x y → Tendsto (fun n => (J n).sep μ x y) atTop (𝓝 0)

def EventuallyJoined (μ : Measure Ω) (J : ℕ → Random E Ω) :=
  ∀ x y, E.r x y → ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ((J n).part ω).r x y

/-- Equation (5). The constraint at n itself gives finite classes. -/
def tail (J : ℕ → Random E Ω) (n : ℕ) : Random E Ω where
  part ω := {
    r := fun x y => ∀ j, n ≤ j → ((J j).part ω).r x y
    iseqv := ⟨fun x j _ => ((J j).part ω).refl x,
      fun h j l => ((J j).part ω).symm (h j l),fun h g j l =>
        ((J j).part ω).trans (h j l) (g j l)⟩
    test := Measurable.forall fun j => measurable_const.imp ((J j).part ω).test
    fin := fun x => (((J n).part ω).fin x).subset fun _ h => h n le_rfl }
  sub ω x y h := (J n).sub ω x y (h n le_rfl)
  test := Measurable.forall fun j => measurable_const.imp (J j).test

theorem tail_increasing (J : ℕ → Random E Ω) : Increasing (tail J) :=
  fun _ _ l _ _ _ h j e => h j (l.trans e)

theorem tail_join {μ : Measure Ω} {J : ℕ → Random E Ω}
    (h : EventuallyJoined μ J) : EventuallyJoined μ (tail J) := by
  intro x y e
  filter_upwards [h x y e] with ω hω
  obtain ⟨k,hk⟩ := eventually_atTop.mp hω
  exact (eventually_ge_atTop k).mono fun n hn j l => hk j (hn.trans l)

/-- Increasing partitions have vanishing separation for a pair exactly when
the pair eventually joins almost surely. The null set can depend on the pair. -/
theorem increasing_iff (μ : Measure Ω) [IsProbabilityMeasure μ] (J : ℕ → Random E Ω)
    (h : Increasing J) : Vanishing μ J ↔ EventuallyJoined μ J := by
  have lim (x y : X) : Tendsto (fun i => (J i).sep μ x y) atTop
      (𝓝 (μ.real (⋂ n, (J n).cut x y))) := by
    apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mpr
    exact tendsto_measure_iInter_atTop (fun i => ((J i).cut_measurable x y).nullMeasurableSet)
      (fun i j l ω no e => no (h i j l ω x y e)) ⟨0,measure_ne_top _ _⟩
  have eq (x y : X) : {ω | ¬ ∀ᶠ n in atTop, ((J n).part ω).r x y} =
      ⋂ n, (J n).cut x y := by
    ext ω
    rw [mem_iInter]
    refine ⟨fun no n good => no ((eventually_ge_atTop n).mono fun j l => h n j l ω x y good),?_⟩
    rintro no a
    obtain ⟨n,hn⟩ := a.exists
    exact no n hn
  constructor
  · intro v x y e
    rw [ae_iff,eq]
    exact (measureReal_eq_zero_iff).mp (tendsto_nhds_unique (lim x y) (v x y e))
  · intro v x y e
    specialize v x y e
    rw [ae_iff,eq] at v
    simpa only [(measureReal_eq_zero_iff).mpr v] using lim x y

end RandomFinitePartitions
