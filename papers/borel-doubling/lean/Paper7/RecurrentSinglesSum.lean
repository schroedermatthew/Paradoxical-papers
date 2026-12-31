import Paper7.RecurrentSinglesBase

/-! # Paper 7, §7.1. The uncharged singleton tests

The incoming sign realizes the maximum of the adjusted game bounds
and each outgoing sign realizes the minimum. For a reserved higher
departure the truncation is taken beyond its level before removing
that one summand from the ordinary test.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

def SingleCost : Prop :=
  ∀ {z : Raw}, Interior n {1} z → ∀ t : ℤ, ∀ l : ℕ, ∃ m ≥ l,
    (∑ i ∈ Finset.range (m+1), G.cost i (z (1,i)) t) ≤ Threshold.cutoff k P.R t

theorem raw_sum (hn : 2 ≤ n) (bound : G.SingleCost) (t : ℤ)
    (I O : Finset (Threshold.Palette n)) (hi : I.card = n) (ho : O.card = n+1)
    (dis : Disjoint I O) (g : (j : ℕ) → Fin ((G.levels hn).d j)) (l : ℕ) :
    ∃ m ≥ l, (∑ i ∈ I, (G.levels hn).V t i) -
      (∑ i ∈ O, ((G.levels hn).base (t-1) i).w) -
      (∑ j ∈ Finset.range m, ((G.levels hn).upper j t (g j)).w) ≤
        Threshold.cutoff k (P.R+1) t := by
  let L := G.levels hn
  choose a ha using fun i => ((L.base t i).realize).1
  choose b hb using fun i => ((L.base (t-1) i).realize).2
  choose c hc using fun j => ((L.upper j t (g j)).realize).2
  let f : ℕ → Slot
    | 0 => (0,false)
    | j+1 => upperSlot (n := n) (j+1) (fun _ => c j) (g j)
  have hf (i) (pos : 0 < i) : f i ∈ (plan n i).slots := by
    cases i with
    | zero => omega
    | succ j => exact upperSlot_valid (n := n) (i := j+1) (fun _ => c j) (g j)
  obtain ⟨z,hz,inc,out,upper⟩ := signed_singleton I O hi ho dis a b f hf
  have base_in (i : Threshold.Palette n) : G.A (signed a i) t = L.V t i := ha i
  have base_out (i : Threshold.Palette n) :
      G.B 0 (signed b i) (t-1) = (L.base (t-1) i).w := hb i
  have base_eq : G.cost 0 (z (1,0)) t =
      (∑ i ∈ I, L.V t i) - (∑ i ∈ O, (L.base (t-1) i).w) := by
    rw [cost,inc,out,Finset.sum_image (signed_inj a).injOn,
      Finset.sum_image (signed_inj b).injOn,plan_zero]
    have e : ((base n).height : ℤ) = 1 := by simp [base]
    simp only [e,base_in,base_out]
  have upper_eq (j : ℕ) :
      G.cost (j+1) (z (1,j+1)) t = -(L.upper j t (g j)).w := by
    obtain ⟨h₁,h₂⟩ := upper (j+1) (Nat.succ_pos _)
    rw [cost,h₁,h₂,Finset.sum_empty,zero_sub,Finset.sum_singleton]
    exact congrArg Neg.neg (hc j)
  obtain ⟨m,hm,h⟩ := bound hz t l
  refine ⟨m,hm,le_trans ?_ (cutoff_succ _ _ _)⟩
  rw [Finset.sum_range_succ',base_eq] at h
  simp only [upper_eq,Finset.sum_neg_distrib] at h
  rw [sub_eq_add_neg,add_comm]
  exact h

end Paper7.Recurrent.Game.Values
