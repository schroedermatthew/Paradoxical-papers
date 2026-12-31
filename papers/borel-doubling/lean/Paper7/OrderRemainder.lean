import Paper7.OrderForest

/-!
# Paper 7, §9.2. Agreement of the local remainder with the whole past

At a stopping vertex, counting the available words modulo k gives exactly
the residue of the size of the whole past used in the paper. Each child
contributes its full residue, including children which already closed a cell.
-/

noncomputable section
open Classical
namespace Paper7.Ordering
open Cells Pairing

variable {I X : Type*} {k : ℕ}

theorem Cells.card_collect (C : Finset I) (A : I → Pool I) :
    (collect C A).card = (∑ i ∈ C, (A i).card) + 1 := by
  let P := fun i => (A i).image (List.cons i)
  have hd : (↑C : Set I).PairwiseDisjoint P := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v,_,h⟩ := Finset.mem_image.mp hw'
    exact hne (List.cons.inj h).1.symm
  have e : [] ∉ C.biUnion P := by simp [P]
  unfold collect
  rw [Finset.card_insert_of_notMem e, Finset.card_biUnion hd]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)

theorem Cells.reserve_size (hk : 2 ≤ k) {S : Pool I} (h : Ready k S) :
    (give k S).card = S.card % k := by
  have := h.choose_spec.1
  have := Nat.mod_lt S.card (show 0 < k by omega)
  rw [give,dite_eq_left h,reserve_card (by omega)]

theorem Cells.give_mod (hk : 2 ≤ k) (S : Pool I) :
    (give k S).card % k = S.card % k := by
  by_cases h : Ready k S
  · rw [reserve_size hk h,Nat.mod_mod]
  · rw [give,dite_eq_right h]

namespace Forest

variable [MeasurableSpace X] [Fintype I] (F : Forest I X)

/-- Every already emitted group had size divisible by k. Neither removing
these groups nor passing the remainder changes the residue of the past. -/
theorem residue (hk : 2 ≤ k) (x : X) :
    (F.raw (alternates I k hk) x).card % k = (past F.g F.a x).ncard % k := by
  let _ : LinearOrder I :=
    LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have same (t : X) : inputs F.g F.a t = F.children t := by
    ext i
    rw [mem_inputs,F.mem_child]
  induction x using WellFounded.induction (measure F.rank).wf with
  | h x ih =>
    rw [F.raw_eq,card_collect,past_card F.g F.a F.rank F.rise,same]
    let S := fun i => F.raw (alternates I k hk) ((F.g i).symm x)
    let P := fun i => past F.g F.a ((F.g i).symm x)
    have he : (∑ i ∈ F.children x, (give k (S i)).card) % k =
        (∑ i ∈ F.children x, (P i).ncard) % k := by
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := F.children x) (f := fun i => (P i).ncard)]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [give_mod hk]
      have lt := F.rise ((F.g i).symm x)
      rw [F.parent_child hi] at lt
      exact ih _ lt
    change ((∑ i ∈ F.children x, (give k (S i)).card) + 1) % k = _
    rw [Nat.add_mod,he,← Nat.add_mod]

/-- The precise number passed from a completed cell is r_C of §9.2. -/
theorem remainder (hk : 2 ≤ k) (x : X) (h : Ready k (F.raw (alternates I k hk) x)) :
    (give k (F.raw (alternates I k hk) x)).card = (past F.g F.a x).ncard % k := by
  rw [reserve_size hk h,F.residue hk]

end Forest
end Paper7.Ordering
