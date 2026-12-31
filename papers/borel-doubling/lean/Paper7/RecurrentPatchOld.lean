import Paper7.RecurrentSinglesBase

/-! # Paper 7 §7.2. Charging the older incidences

The bound counts both arrivals and departures. For arrows at level i
the incoming extremum is available from step s+Hᵢ and the outgoing
one from step s. This works at the base too since H₀ = 1.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

namespace Charges

theorem before_mono {L : Threshold.Levels n} {t s : ℤ}
    (ih : ∀ q < t, L.Good k q) (le : s < t) : L.W k s ≤ L.W k (t-1) := by
  have h (u : ℤ) (i : ℕ) (eq : u + i = t - 1) : L.W k u ≤ L.W k (t-1) := by
    induction i generalizing u with
    | zero => simp at eq;rw [eq]
    | succ i h =>
      refine le_trans ?_ (h (u+1) (by omega))
      have m := (ih (u+1) (by omega)).mono
      rw [add_sub_cancel_right] at m
      unfold Threshold.Levels.W
      omega
  exact h s (t-1-s).toNat (by omega)

theorem nonneg {L : Threshold.Levels n} {t s : ℤ} (ih : ∀ q < t, L.Good k q)
    (le : s < t) : 0 ≤ L.W k s := by
  have h := (ih _ le).nonpos
  unfold Threshold.Levels.W
  omega

variable {t s : ℤ} {i : ℕ} {a : Slot} {hn : 2 ≤ n}

theorem old_pair (ih : ∀ q < t, (G.levels hn).Good k q) (hs : s < t)
    (ha : a ∈ (plan n i).slots) :
    |G.A a (s - (plan n i).height)| ≤ (plan n i).budget * (G.levels hn).W k (t-1) ∧
    |G.B i a (s - (plan n i).height)| ≤ (plan n i).budget * (G.levels hn).W k (t-1) := by
  have le := mul_le_mul_of_nonneg_left (before_mono ih hs)
    (Int.natCast_nonneg (plan n i).budget)
  suffices
      |G.A a (s - (plan n i).height)| ≤ (plan n i).budget * (G.levels hn).W k s ∧
      |G.B i a (s - (plan n i).height)| ≤ (plan n i).budget * (G.levels hn).W k s from
    ⟨this.1.trans le,this.2.trans le⟩
  cases i with
  | zero =>
    have lt : a.1 < 4*n+1 := by simpa [base,Rule.stop] using (Rule.mem_slots.mp ha).2
    have e := (ih s hs).baseOld ⟨a.1,lt⟩ a.2
    rw [plan_zero]
    simp only [base,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,mul_assoc]
    exact e
  | succ i =>
    obtain ⟨lo,hi⟩ := Rule.mem_slots.mp ha
    unfold Rule.stop at hi
    let r : Fin (plan n (i+1)).width := ⟨a.1 - (plan n (i+1)).start,by omega⟩
    have e := (ih s hs).positive i r a.2
    change |G.A ((plan n (i+1)).start + r.val,a.2) _| ≤ _ ∧
      |G.B (i+1) ((plan n (i+1)).start + r.val,a.2) _| ≤ _ at e
    rw [show (plan n (i+1)).start + r.val = a.1 from Nat.add_sub_of_le lo] at e
    rw [(target_formula (Nat.succ_pos _)).1,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact e

theorem old_cost (ih : ∀ q < t, (G.levels hn).Good k q)
    {V : Finset Γ} {z : Raw} (h : Interior n V z) {v : Γ} (hv : v ∈ V)
    (hs : s + (plan n i).height < t) :
    -G.cost i (z (v,i)) s ≤
      ((plan n i).slots.card:ℤ) * (plan n i).budget * (G.levels hn).W k (t-1) := by
  let U : ℤ := (plan n i).budget * (G.levels hn).W k (t-1)
  have pos : 0 ≤ U := mul_nonneg (Int.natCast_nonneg _) (nonneg ih (by omega))
  have out (a) (ha : a ∈ (z (v,i)).out) :
      G.B i a (s-(plan n i).height) ≤ U :=
    (le_abs_self _).trans (old_pair G ih (by omega : s < t) ((h.valid _ hv _).1 ha)).2
  have inc (a) (ha : a ∈ (z (v,i)).inc) : -G.A a s ≤ U := by
    have le := (old_pair G ih hs ((h.valid _ hv _).2 ha)).1
    rw [add_sub_cancel_right] at le
    exact (neg_le_abs _).trans le
  have bound := add_le_add (Finset.sum_le_sum out) (Finset.sum_le_sum inc)
  rw [Finset.sum_neg_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← add_mul,← Nat.cast_add] at bound
  have size : (z (v,i)).out.card + (z (v,i)).inc.card ≤ (plan n i).slots.card :=
    by rw [slot_count];exact incidence_bound h hv _
  rw [cost,neg_sub,sub_eq_add_neg,mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) pos)

end Charges
end Paper7.Recurrent.Game.Values