import Paper9.GermCommon
import Paper9.GermSwap
import Paper9.GermWalk
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-! Proposition 8. Select compatible germs successively and generate
tower relations by longer finite prefixes of a countable family. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
variable (D : ℕ → Tame X)

theorem chain (inc : ∀ n x y, (D n).r x y → (D (n+1)).r x y) :
    ∃ A : ∀ n, Atlas (D n) univ, (∀ n, (A n).Full) ∧
      ∀ i j, i ≤ j → ∀ f x, (A i).has f x → (A j).has f x := by
  classical
  let U (n : ℕ) := {A : Atlas (D n) univ // A.Full}
  have step (n : ℕ) (a : U n) : ∃ b : U (n+1), ∀ f x, a.1.has f x → b.1.has f x := by
    obtain ⟨b,hb,h⟩ := extension a.1 (inc n)
    exact ⟨⟨b,hb⟩,fun _ _ r => h r⟩
  choose nxt hn using step
  obtain ⟨b,hb⟩ := exists_full (D 0)
  let A : ∀ n, U n := Nat.rec (motive := U) ⟨b,hb⟩ nxt
  refine ⟨fun n => (A n).1,fun n => (A n).2,?_⟩
  intro i j le f x hi
  induction j,le using Nat.le_induction with
  | base => exact hi
  | succ j _ ih => exact hn j (A j) f x ih

omit [CompactSpace X] in
theorem enumerate (A : ∀ n, Atlas (D n) univ) (full : ∀ n, (A n).Full) :
    ∃ f : ℕ → H X, (∀ j, ∃ n, ∀ x, (A n).has (f j) x) ∧
      ∀ n x y, (D n).r x y → ∃ j, f j x = y := by
  choose L hc hl cover using fun n => chart_cover (full n)
  obtain ⟨f,e⟩ := ((countable_iUnion hc).insert (Homeomorph.refl X)).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨f,?_,?_⟩
  · intro j
    have h := mem_range_self (f := f) j
    rw [← e] at h
    rcases h with h|h
    · rw [h]
      exact ⟨0,fun _ => (A 0).refl (mem_univ _)⟩
    obtain ⟨n,h⟩ := mem_iUnion.mp h
    exact ⟨n,hl _ _ h⟩
  · intro n x y h
    obtain ⟨g,hg,eg⟩ := cover n x y h
    obtain ⟨j,rfl⟩ := (show g ∈ range f by rw [← e]; exact .inr (mem_iUnion.mpr ⟨n,hg⟩))
    exact ⟨j,eg⟩

theorem proposition8 (inc : ∀ n x y, (D n).r x y → (D (n+1)).r x y) :
    IsAF (fun x y => ∃ n, (D n).r x y) := by
  classical
  obtain ⟨A,full,mono⟩ := chain D inc
  obtain ⟨f,stage,cover⟩ := enumerate D A full
  choose m hm using stage
  let L (n : ℕ) := f '' (↑(Finset.range n) : Set ℕ)
  let N (n : ℕ) := (Finset.range n).sup m
  have hall (n) : ∀ g ∈ L n, ∀ x, (A (N n)).has g x := by
    rintro _ ⟨j,hj,rfl⟩ x
    exact mono _ _ (Finset.le_sup (f := m) hj) _ _ (hm j x)
  refine ⟨fun n => Walk (L n),fun n => Walk.tower (hall n)
    ((Finset.range n).finite_toSet.image f),?_,?_⟩
  · intro n x y r
    exact Walk.mono (image_mono (Finset.range_mono (Nat.le_succ n))) r
  · intro x y
    constructor
    · rintro ⟨n,r⟩
      obtain ⟨j,rfl⟩ := cover n x y r
      exact ⟨j+1,Walk.next Walk.start (.inl (mem_image_of_mem f
        (Finset.mem_range.mpr (Nat.lt_succ_self j))))⟩
    · rintro ⟨n,h⟩; exact ⟨N n,Walk.inside (hall n) h⟩

end Paper9.Germ
