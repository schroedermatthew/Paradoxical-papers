import SubexponentialRanks.Paths
import SubexponentialRanks.Coloring
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # §§1.2 and 3.1. Borel finite sums and maximizing successor maps -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

theorem enumeration (G : LocallyFinite R) :
    ∃ f : ℕ → X → X, (∀ j, Measurable (f j)) ∧ ∀ x y, R x y → ∃ j, f j x = y := by
  obtain ⟨F,mF,c,u⟩ := Paper1.exists_partial_functions G.test.setOf G.finite
  obtain ⟨d,s⟩ := exists_surjective_nat (List Bool)
  let f i := Paper1.swapAlong (F (d i))
  refine ⟨f,fun i => Paper1.measurable_swapAlong (mF _) (u _),?_⟩
  intro x y e
  have mem : (x,y) ∈ ⋃ i, F i := by rw [c]; exact e
  obtain ⟨i,hi⟩ := mem_iUnion.mp mem
  obtain ⟨i,rfl⟩ := s i
  exact ⟨i,Paper1.swapAlong_eq (u _) hi⟩

theorem measurable_sum (G : LocallyFinite R) {v : X → ℝ} (h : Measurable v) :
    Measurable fun x => ∑ y ∈ (G.finite x).toFinset, v y := by
  obtain ⟨f,m,e⟩ := enumeration G
  let T (x : X) := {i | R x (f i x) ∧ ∀ j, j < i → f j x ≠ f i x}
  let a (i : ℕ) (x : X) := if i ∈ T x then v (f i x) else 0
  have b (i : ℕ) : Measurable (a i) :=
    Measurable.ite ((G.test.comp (measurable_id.prodMk (m i))).and
      (Measurable.forall fun j => measurable_const.imp ((m j).eq (m i)).not)).setOf
      (h.comp (m i)) measurable_const
  have t (x : X) : ∑' i, a i x = ∑ y ∈ (G.finite x).toFinset, v y := by
    have inj : InjOn (fun i => f i x) (T x) := by
      intro i hi j hj eq
      exact le_antisymm (le_of_not_gt fun g => hi.2 _ g eq.symm)
        (le_of_not_gt fun g => hj.2 _ g eq)
    have fin : (T x).Finite := (G.finite x).of_injOn (f := fun i => f i x) (fun i h => h.1) inj
    rw [tsum_eq_sum (s := fin.toFinset) (fun i hi => ite_eq_right
      (show i ∉ T x by simpa using hi))]
    refine Finset.sum_bij (fun i _ => f i x) ?_ ?_ ?_ ?_
    · exact fun i hi => (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hi).1
    · exact fun _ hi _ hj => inj (fin.mem_toFinset.mp hi) (fin.mem_toFinset.mp hj)
    · intro y hy
      have r : R x y := (Set.Finite.mem_toFinset _).mp hy
      have hit := e x y r
      have z := Nat.find_spec hit
      exact ⟨Nat.find hit,fin.mem_toFinset.mpr ⟨z.symm ▸ r,
        fun j l a => Nat.find_min hit l (a.trans z)⟩,z⟩
    · exact fun i hi => ite_eq_left (fin.mem_toFinset.mp hi)
  simp_rw [← t]
  exact Measurable.tsum b

theorem maximizing (G : LocallyFinite R) (nonempty : ∀ x, ∃ y, R x y)
    {v : X → ℝ} (h : Measurable v) :
    ∃ P : X → X, Measurable P ∧ (∀ x, R x (P x)) ∧ ∀ x y, R x y → v y ≤ v (P x) := by
  obtain ⟨f,m,e⟩ := enumeration G
  let a (i : ℕ) (x : X) := R x (f i x) ∧ ∀ y, R x y → v y ≤ v (f i x)
  have b (i) : MeasurableSet {x | a i x} :=
    ((G.test.comp (measurable_id.prodMk (m i))).and
      (forallNeighbors G (p := fun x y => v y ≤ v (f i x))
      (measurableSet_le (h.comp measurable_snd) ((h.comp (m i)).comp measurable_fst)).mem)).setOf
  have hit (x) : ∃ i, a i x := by
    obtain ⟨z,hz⟩ := nonempty x
    obtain ⟨y,hy,top⟩ := (G.finite x).toFinset.exists_max_image v
      ⟨z,(Set.Finite.mem_toFinset _).mpr hz⟩
    have r : R x y := (Set.Finite.mem_toFinset _).mp hy
    obtain ⟨i,rfl⟩ := e x y r
    exact ⟨i,r,fun z t => top z ((Set.Finite.mem_toFinset _).mpr t)⟩
  exact ⟨fun x => f (Nat.find (hit x)) x,Measurable.find m b hit,
    fun x => (Nat.find_spec (hit x)).1,fun x => (Nat.find_spec (hit x)).2⟩

end SubexponentialRanks
