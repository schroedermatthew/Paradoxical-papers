import SubexponentialRanks.Paths

/-! # Lemma 2. Neighbor counts for powers of a finite-to-one map -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Orbit

private theorem ncard_biUnion {X Y : Type} {S : Set X} (s : S.Finite) (A : X → Set Y)
    (m : ℕ) (h : ∀ y ∈ S, (A y).ncard ≤ m) : (⋃ y ∈ S, A y).ncard ≤ S.ncard*m := by
  induction S, s using Set.Finite.induction_on with
  | empty => simp
  | @insert x S hn hs ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hn hs,add_mul,one_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h _ (mem_insert _ _))
      (ih fun y hy => h y (mem_insert_of_mem _ hy)))

variable {X : Type} {P : X → X} {d : ℕ}

def Fibers (P : X → X) (d : ℕ) :=
  ∀ x, {y | P y = x}.Finite ∧ {y | P y = x}.ncard ≤ d

theorem powers (h : Fibers P d) (n : ℕ) : Fibers P^[n] (d^n) := by
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    let A (z : X) := {y | P y = z}
    have eq : {y | P^[n+1] y = x} = ⋃ z ∈ {z | P^[n] z = x}, A z := by
      ext
      simp [A,Function.iterate_succ_apply]
    rw [eq,pow_succ]
    exact ⟨(ih x).1.biUnion (fun z _ => (h z).1),
      (ncard_biUnion (ih x).1 A d (fun z _ => (h z).2)).trans (Nat.mul_le_mul_right _ (ih x).2)⟩

def near (P : X → X) (L : ℕ) (x y : X) :=
  ∃ k, k < L ∧ (P^[k+1] x = y ∨ P^[k+1] y = x)

def bound (d L : ℕ) := ∑ k ∈ Finset.range L, (1 + d^(k+1))

theorem neighbors (h : Fibers P d) (L : ℕ) (x : X) :
    {y | near P L x y}.Finite ∧ {y | near P L x y}.ncard ≤ bound d L := by
  induction L with
  | zero => simp [near,bound]
  | succ L ih =>
    have eq : {y | near P (L+1) x y} =
        {y | near P L x y} ∪ ({P^[L+1] x} ∪ {y | P^[L+1] y = x}) := by
      ext y
      refine ⟨?_,?_⟩
      · rintro ⟨k,hk,e⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|rfl
        · exact .inl ⟨k,l,e⟩
        · exact .inr (Or.imp_left Eq.symm e)
      · rintro (⟨k,hk,e⟩|e)
        · exact ⟨k,by omega,e⟩
        · exact ⟨L,Nat.lt_succ_self _,Or.imp_left Eq.symm e⟩
    rw [eq,bound,Finset.sum_range_succ]
    have n := powers h (L+1) x
    exact ⟨ih.1.union ((finite_singleton _).union n.1),(ncard_union_le _ _).trans
      (Nat.add_le_add ih.2 ((ncard_union_le _ _).trans
        (Nat.add_le_add (ncard_singleton _).le n.2)))⟩

theorem locally [MeasurableSpace X] [StandardBorelSpace X] (m : Measurable P)
    (h : Fibers P d) (L : ℕ) : LocallyFinite (near P L) :=
  ⟨Measurable.exists fun k => measurable_const.and
      ((((m.iterate (k+1)).comp measurable_fst).eq measurable_snd).or
      (((m.iterate (k+1)).comp measurable_snd).eq measurable_fst)),
    fun x => (neighbors h L x).1⟩

end Orbit
end SubexponentialRanks
