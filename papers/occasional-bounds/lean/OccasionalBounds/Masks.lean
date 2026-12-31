import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Polish

/-! # §2. Countable Borel sections, first step

A self-contained reduction of the enumeration in [K, Theorem 18.10] to
analytic separation. A mask is a countable list of Borel sets on each
of which the projection is injective.
-/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace OccasionalBounds.Uniformization

variable {D X : Type} [MeasurableSpace D] {f : D → X}

structure Mask (f : D → X) where
  part : ℕ → Set D
  borel : ∀ n, MeasurableSet (part n)
  inj : ∀ n, InjOn f (part n)

namespace Mask
variable (M : Mask f)
def avoids (z : D) := ∀ i, z ∉ M.part i

theorem test : Measurable M.avoids := Measurable.forall fun i => (M.borel i).mem.not

def empty (f : D → X) : Mask f :=
  ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun _ => injOn_empty f⟩

def add (s : Set D) (m : MeasurableSet s) (i : InjOn f s) : Mask f where
  part n := Nat.casesOn n s M.part
  borel := by rintro (_|k); exact m; exact M.borel k
  inj := by rintro (_|k); exact i; exact M.inj k

theorem combine {ι : Type} [Countable ι] [Nonempty ι] (m : ι → Mask f) :
    ∃ A : Mask f, ∀ i z, A.avoids z → (m i).avoids z := by
  obtain ⟨a,onto⟩ := exists_surjective_nat (ι × ℕ)
  refine ⟨⟨fun n => (m (a n).1).part (a n).2,fun _ => Mask.borel _ _,fun _ => Mask.inj _ _⟩,?_⟩
  intro i z h k
  obtain ⟨n,e⟩ := onto (i,k)
  have a' : z ∉ (m (a n).1).part (a n).2 := h n
  simpa only [e] using a'
end Mask

/-- Simultaneously choose points in all windows, in one fiber and
outside every part of a prescribed mask. -/
def Good (f : D → X) (U : ℕ → Set D) (M : Mask f) (z : ℕ → D) :=
  ∀ i, z i ∈ U i ∧ M.avoids (z i) ∧ f (z i) = f (z 0)

def Large (f : D → X) (U : ℕ → Set D) := ∀ M : Mask f, ∃ z, Good f U M z

variable [MeasurableSpace X] [StandardBorelSpace D] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

/-- If the projection of a Borel family of tuples is one-to-one under f,
separate opposite bits of a countable code to obtain an injective Borel hull. -/
theorem hull (hf : Measurable f) (S : Set (ℕ → D)) (hs : MeasurableSet S) (j : ℕ)
    (single : ∀ a ∈ S, ∀ b ∈ S, f (a j) = f (b j) → a j = b j) :
    ∃ U, MeasurableSet U ∧ InjOn f U ∧ ∀ a ∈ S, a j ∈ U := by
  obtain ⟨c,mc,ic⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated D
  let A (n : ℕ) (v : Bool) := S ∩ {z | c (z j) n = v}
  have me (n v) : MeasurableSet (A n v) :=
    hs.inter (measurableSet_eq_fun (((measurable_pi_apply n).comp mc).comp
      (measurable_pi_apply j)) measurable_const)
  let g (z : ℕ → D) := f (z j)
  have an (n v) := (me n v).analyticSet_image (f := g) (hf.comp (measurable_pi_apply j))
  have sep (n : ℕ) : MeasurablySeparable (g '' A n true) (g '' A n false) := by
    apply (an n _).measurablySeparable (an n _)
    rw [Set.disjoint_left]
    rintro _ ⟨a,⟨ha,ea⟩,rfl⟩ ⟨b,⟨hb,eb⟩,e⟩
    have ab := single b hb a ha e
    change c (b j) n = false at eb
    rw [ab,show c (a j) n = true from ea] at eb
    contradiction
  unfold MeasurablySeparable at sep
  choose B yes no mb using sep
  refine ⟨{x | ∀ n, c x n = true ↔ f x ∈ B n},?_,?_,?_⟩
  · exact (Measurable.forall fun n => (((measurable_pi_apply n).comp mc).eq measurable_const).iff
      ((mb n).preimage hf).mem).setOf
  · intro x hx y hy e
    apply ic
    funext n
    exact Bool.eq_iff_iff.mpr (by rw [hx n,hy n,e])
  · intro a ha n
    constructor
    · exact fun h => yes n ⟨a,⟨ha,h⟩,rfl⟩
    · intro h
      by_contra bad
      exact (disjoint_left.mp (no n)) ⟨a,⟨ha,Bool.eq_false_iff.mpr bad⟩,rfl⟩ h

/-- The j-th coordinate must still admit two different choices in
some common fiber after any countable list of removals. -/
theorem split (hf : Measurable f) {U : ℕ → Set D} (b : ∀ i, MeasurableSet (U i))
    (large : Large f U) (j : ℕ) (M : Mask f) :
    ∃ a b, Good f U M a ∧ Good f U M b ∧ f (a j) = f (b j) ∧ a j ≠ b j := by
  by_contra! failure
  let S := {a | Good f U M a}
  have m : MeasurableSet S := by
    exact (Measurable.forall fun i => ((b i).preimage (measurable_pi_apply i)).mem.and
      ((M.test.comp (measurable_pi_apply i)).and
        ((hf.comp (measurable_pi_apply i)).eq (hf.comp (measurable_pi_apply 0))))).setOf
  obtain ⟨V,mv,iv,cover⟩ := hull hf S m j (fun a ha b hb => failure a b ha hb)
  obtain ⟨z,h⟩ := large (M.add V mv iv)
  have g : z ∈ S := fun i => ⟨(h i).1,fun n => (h i).2.1 (n+1),(h i).2.2⟩
  exact (h j).2.1 0 (cover z g)

end OccasionalBounds.Uniformization
