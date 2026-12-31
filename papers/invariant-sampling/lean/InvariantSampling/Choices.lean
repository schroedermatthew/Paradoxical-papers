import InvariantSampling.ChoicesHyper
import InvariantSampling.ChoicesMerge

/-! Theorem A of Invariant choices, random averaging and smoothness.
For a countable group acting by Borel maps, the right Følner criterion
makes coherent list solvability equivalent to hyperfiniteness. The finite
alphabets are coded by Fin. Time n corresponds to printed time n + 1. -/

namespace InvariantSampling.Choices

open Finset

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Fix the partitions and their tests recursively *before* solving the lists. -/
theorem solvable_hyperfinite (amen : RightFolner G) (solve : Solvable G X) :
    Hyperfinite G X := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat G
  let S (n : ℕ) := insert 1 ((range n).image e)
  have exhaust (g : G) : ∃ N, ∀ n ≥ N, g ∈ S n := by
    obtain ⟨i,rfl⟩ := he g
    exact ⟨i+1,fun n hn =>
      mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr hn,rfl⟩)⟩
  choose p hp using fun (n : ℕ) (D : Finset G) =>
    finite_partitions (X := X) amen (window D (S n)) (mem_insert_self _ _) (2^(n+1))
  let L : ℕ → Finset G := Nat.rec {1} fun n D => advance D (p n D).moves
  let P (n : ℕ) := p n (L n)
  let W (n : ℕ) := (P n).bad (window (L n) (S n))
  obtain ⟨s,hs,coh,success⟩ := solve (fun n => (P n).d) (fun n => (P n).pos) W
    (fun n => (P n).borel_bad _) (fun n => hp n (L n))
  refine lemma1 L S (fun n => (P n).moves) (fun n => (P n).d) (fun n => (P n).pos)
    (fun n => (P n).relation) (fun n => (P n).bound) rfl (fun _ => rfl) exhaust
    s hs coh ?_
  intro y
  obtain ⟨x,hx,win⟩ := success y
  refine ⟨x,hx,fun N => ?_⟩
  obtain ⟨n,hn,good⟩ := win N
  exact ⟨n,hn,((P n).good _ _ _).mp good⟩

/-- Theorem A. A coherent answer must have one repeatedly successful point in
each orbit. Stabilizers are arbitrary. -/
theorem theoremA (amen : RightFolner G) : Hyperfinite G X ↔ Solvable G X :=
  ⟨hyperfinite_solvable, solvable_hyperfinite amen⟩

end InvariantSampling.Choices
