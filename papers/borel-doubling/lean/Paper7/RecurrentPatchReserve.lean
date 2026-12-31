import Paper7.RecurrentPatchOld
import Paper7.RecurrentInequality
import Paper7.RecurrentTargetHeight

/-! # Paper 7 §7.2. Selecting the inexpensive departures -/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

namespace Charges

variable {hn : 2 ≤ n} {j l : ℕ} {t s : ℤ}

theorem cheap_pair (ih : ∀ q < t, (G.levels hn).Good k q) (s : ℤ)
    (l : ℕ) (i : Fin (plan n (l+1)).width) :
    ∃ r : Fin (plan n (l+1)).width, ∃ d : Bool, i ≠ r ∧
      (s < t → (G.levels hn).E l *
        G.B (l+1) (upperSlot (n := n) (l+1) (fun _ => d) r) (s - (plan n (l+1)).height) ≤
         (G.levels hn).W k (t-1)) := by
  let L := G.levels hn
  have choose : ∃ r : Fin (L.d l), i ≠ r ∧
      (s < t → L.E l * (L.upper l s r).v ≤ L.W k (t-1)) := by
    by_cases h : s < t
    · obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp ((ih s h).cheap l)
      by_cases eq : i = u
      · exact ⟨v,eq.symm ▸ ne,fun _ =>
          (Finset.mem_filter.mp hv).2.trans (before_mono ih (by omega))⟩
      · exact ⟨u,eq,fun _ => (Finset.mem_filter.mp hu).2.trans (before_mono ih (by omega))⟩
    · have hd := L.hd l
      let u : Fin (L.d l) := ⟨0,by omega⟩
      let v : Fin (L.d l) := ⟨1,by omega⟩
      by_cases eq : i = u
      · exact ⟨v,eq.symm ▸ (show u ≠ v from fun e => Nat.zero_ne_one (congrArg Fin.val e)),
          fun lt => (h lt).elim⟩
      · exact ⟨u,eq,fun lt => (h lt).elim⟩
  obtain ⟨r,ne,win⟩ := choose
  obtain ⟨d,sign⟩ := (L.upper l s r).realize.2
  exact ⟨r,d,ne,fun h => (mul_le_mul_of_nonneg_left
    (sign.trans_le (L.upper l s r).w_le_v) (L.hE l).le).trans (win h)⟩

def localTime (x : Z n) (j : ℕ) (t : ℤ) := time x (t - (plan n (j+1)).height)

theorem early (x : Z n) (t : ℤ) {v : Γ} (hv : v ∈ vertices (plan n (j+1)).patch)
    {i} (lt : i < j+1) : localTime x j t v + (plan n i).height < t := by
  have h := earlier_time x 1 t lt hv
  simp only [height_one,add_zero,one_mul] at h
  unfold localTime time
  omega

theorem reserve (ih : ∀ q < t, (G.levels hn).Good k q) (x : Z n)
    (i : Fin (plan n (j+1)).width) :
    ∃ (r : Fin (plan n (j+1)).width) (b : Bool) (out : Γ → ℕ → Slot),
      i ≠ r ∧ (∀ v l, out v l ∈ (plan n l).slots) ∧
      out 1 (j+1) = upperSlot (n := n) (j+1) (fun _ => b) r ∧
      ∀ v ∈ vertices (plan n (j+1)).patch, ∀ l, (G.levels hn).E l *
        G.B (l+1) (out v (l+1)) (localTime x j t v - (plan n (l+1)).height) ≤
        (G.levels hn).W k (t-1) := by
  let avoid (l : ℕ) : Fin (plan n (l+1)).width :=
    if e : l = j then e.symm ▸ i else ⟨0,lt_of_lt_of_le (by decide : 0 < 3)
      (width _ _ (Nat.succ_pos _))⟩
  choose r d ne win using fun (v : Γ) (l : ℕ) =>
    cheap_pair G ih (localTime x j t v) l (avoid l)
  let out : Γ → ℕ → Slot
    | _, 0 => ((plan n 0).start,true)
    | v, l+1 => upperSlot (n := n) (l+1) (fun _ => d v l) (r v l)
  refine ⟨r 1 j,d 1 j,out,?_,?_,rfl,?_⟩
  · simpa only [avoid,dite_eq_left rfl] using ne 1 j
  · intro v l
    cases l with
    | zero => exact Place.any_slot _ _
    | succ l => exact upperSlot_valid (n := n) (i := l+1) (fun _ => d v l) (r v l)
  · intro v hv l
    have h := early x t hv (Nat.succ_pos _)
    exact win v l (by omega)

end Charges
end Paper7.Recurrent.Game.Values