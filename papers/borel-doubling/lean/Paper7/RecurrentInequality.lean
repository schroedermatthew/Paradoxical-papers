import Paper7.RecurrentCancellation

/-! # Paper 7, §6.5. The signed patch inequality (8)

First fix a completion to read the heights inside the connected patch.
The strategies give a second completion with the same local data, so
the cutoff attached to each internal edge really is common to both ends.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

def slotsTo (n m : ℕ) := (Finset.range (m+1)).biUnion (fun i => (plan n i).slots)

theorem mem_slotsTo {m : ℕ} {a : Slot} : a ∈ slotsTo n m ↔ level n a ≤ m := by
  simp only [slotsTo,Finset.mem_biUnion,Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨fun ⟨_,h,u⟩ => (level_eq u).trans_le h,fun h => ⟨_,h,slot_mem n a⟩⟩

theorem sum_prediction (x : Z n) (t : ℤ) (v : Γ) (m : ℕ) :
    (∑ a ∈ slotsTo n m, G.prediction x t v a) =
      -(∑ i ∈ Finset.range (m+1), G.cost i (x.val (v,i)) (time x t v)) := by
  have dis : (↑(Finset.range (m+1)) : Set ℕ).PairwiseDisjoint (fun i => (plan n i).slots) :=
    fun _ _ _ _ ne => Finset.disjoint_left.mpr fun _ h l => ne (unique_level h l)
  unfold slotsTo
  rw [Finset.sum_biUnion dis,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← G.cancel i _ ((x.property i).valid v) ((x.property i).sep v)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [prediction,level_eq ha]

theorem common_time {V : Finset Γ} {z : Raw} (c : Connected V) (h : Interior n V z)
    (t : ℤ) : ∃ x : Z n, x ∈ freePart n ∧ (∀ v ∈ V, ∀ i, x.val (v,i) = z (v,i)) ∧
      ∀ v ∈ V, ∀ a, v * edge a ∉ V → actual P x t v a ≤ G.prediction x t v a := by
  obtain ⟨y,_,ey,_⟩ := G.finish c h (fun _ => 0)
  obtain ⟨x,hx,ex,win⟩ := G.finish c h (time y t)
  have eq := patch_height (x := x) (y := y) c
    (fun v hv i => (ex v hv i).trans (ey v hv i).symm)
  refine ⟨x,hx,ex,fun v hv a ha => ?_⟩
  specialize win v hv a ha
  unfold actual prediction test
  rw [ex v hv,show time x t v = time y t v by rw [time,time,eq v hv]]
  refine win.trans ?_
  split
  · exact le_rfl
  split
  · exact le_rfl
  exact G.major _ _

theorem patch_cost {V : Finset Γ} {z : Raw} (c : Connected V) (h : Interior n V z)
    (t : ℤ) (l : ℕ) : ∃ m ≥ l, ∃ x : Z n, (∀ v ∈ V, ∀ i, x.val (v,i) = z (v,i)) ∧
      (∑ v ∈ V, ∑ i ∈ Finset.range (m+1), G.cost i (z (v,i)) (time x t v)) ≤
        ∑ v ∈ V, cutoff k P.R (time x t v) := by
  obtain ⟨x,hx,ex,win⟩ := G.common_time c h t
  let m := max l (P.support.sup (level n))
  have cover : P.support ⊆ slotsTo n m :=
    fun _ h => mem_slotsTo.mpr ((Finset.le_sup h).trans (le_max_right _ _))
  have closed : ∀ a ∈ slotsTo n m, rev a ∈ slotsTo n m := by
    simp [mem_slotsTo]
  have u := cancel_internal V (slotsTo n m) closed
    (fun v a => actual P x t v a - G.prediction x t v a)
    (by
      intro v _ a _
      rw [flip_actual,G.flip_prediction]
      omega)
    (fun v hv a ha => sub_nonpos.mpr (win v hv a ha))
  simp only [Finset.sum_sub_distrib,G.sum_prediction,Finset.sum_neg_distrib] at u
  have b := Finset.sum_le_sum (s := V) (fun v _ => P.balance _ cover (time x t v)
    (v⁻¹ • x) (free_invariant v⁻¹ hx))
  simp only [rise_at,Finset.sum_neg_distrib] at b
  unfold actual at u
  refine ⟨m,le_max_left _ _,x,ex,?_⟩
  rw [Finset.sum_congr (s₁ := V) (s₂ := V) (g := fun v =>
    ∑ i ∈ Finset.range (m+1), G.cost i (x.val (v,i)) (time x t v)) rfl
    (fun v hv => by simp only [ex v hv])]
  omega

theorem single_cost {z : Raw} (h : Interior n {1} z) (t : ℤ) (l : ℕ) :
    ∃ m ≥ l, (∑ i ∈ Finset.range (m+1), G.cost i (z (1,i)) t) ≤ cutoff k P.R t := by
  obtain ⟨m,ge,x,_,cost⟩ := G.patch_cost single_connected h t l
  exact ⟨m,ge,by simpa [time] using cost⟩

end Paper7.Recurrent.Game.Values
