import Paper7.RecurrentPatchCost

/-! # Paper 7 §7.2. Testing many arrivals at one target

The reserved departure is picked using the induction hypothesis at
strictly earlier times. Its pair avoids an arbitrary specified pair,
so that any set of arrivals on the remaining pairs may be prescribed.
The resulting bound is the input of the signed threshold induction.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Game.Values
open Charges
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

theorem patch_costs (hn : 2 ≤ n) (_hk : k < n) (_pos : 0 < k) (t : ℤ)
    (_ht : -((P.R + 1 : ℕ) : ℤ) ≤ t)
    (ih : ∀ s < t, (G.levels hn).Good k s) : (G.levels hn).PatchCosts k t := by
  let L := G.levels hn
  intro j
  refine ⟨N n (j+1),∑ i ∈ Finset.range (j+1), rate n i,
    parameter_budget hn G.basePairs G.upperPairs j,?_⟩
  intro i
  obtain ⟨x,hx⟩ := target_realized hn (Nat.succ_pos j)
  obtain ⟨r,d,out,ne,valid,res,cheap⟩ := reserve G ih (j := j) x i
  refine ⟨r,ne,?_⟩
  intro I avoid
  choose a ha using fun u => (L.upper j t u).realize.1
  obtain ⟨z,hz,hit,fill⟩ := signed_target hn (Nat.succ_pos j) out valid a
    (fun _ => d) r res I avoid
  obtain ⟨m,hm,limit⟩ := total_bound G hx hz hit t
  refine ⟨m,debit G j x out t,fun l _ => debit_bound G ih x cheap l,?_⟩
  apply collect hm (subtotal G j x z t) _ _ _ _ _ _
    (low_total G ih x hz) _ _ limit
  · intro l le
    rw [high_total G x fill l le]
    erw [Finset.sum_image (upperSlot_inj (n := n) (i := j.succ) a).injOn]
    have eq : (∑ u ∈ I, G.A (upperSlot (n := n) (j+1) a u)
        (t - (plan n (j+1)).height)) = ∑ u ∈ I, (L.upper j t u).v :=
      Finset.sum_congr rfl (fun u _ => ha u)
    erw [eq]
  · intro l lt
    exact ite_eq_right (not_le.mpr lt)

end Paper7.Recurrent.Game.Values