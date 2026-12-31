import Paper7.RecurrentPatchReserve
import Paper7.RecurrentPatchSum

/-! # Paper 7 §7.2. Evaluating (8) on the prescribed target

The time function is taken from any prior witness of the target.
The actual completion has the same heights there by internal
connectivity, even after the missing stars are filled.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

namespace Charges

variable {hn : 2 ≤ n} {j : ℕ} {t : ℤ}

abbrev area (n j : ℕ) := vertices (plan n (j+1)).patch

def rate (n i : ℕ) : ℤ := ((plan n i).slots.card:ℤ) * (plan n i).budget

def subtotal (j : ℕ) (x : Z n) (z : Raw) (t : ℤ) (i : ℕ) :=
  ∑ v ∈ area n j, G.cost i (z (v,i)) (localTime x j t v)

def debit (j : ℕ) (x : Z n) (out : Γ → ℕ → Slot) (t : ℤ) (l : ℕ) :=
  if j ≤ l then ∑ v ∈ area n j, G.B (l+1) (out v (l+1))
    (localTime x j t v - (plan n (l+1)).height) else 0

theorem total_bound {x : Z n} (hx : (plan n (j+1)).target x.val 1) {z : Raw}
    (h : Interior n (area n j) z) (hit : (plan n (j+1)).target z 1) (t : ℤ) :
    ∃ m ≥ j+1, (∑ i ∈ Finset.range (m+1), subtotal G j x z t i) ≤ k * (N n (j+1):ℤ) := by
  obtain ⟨m,hm,y,ey,u⟩ := G.patch_cost (target_connected _ (Nat.succ_pos _)) h
    (t - (plan n (j+1)).height) (j+1)
  have hy : (plan n (j+1)).target y.val 1 := by
    intro q hq
    have hv : 1 * FreeGroup.mk q.1 ∈ area n j :=
      by rw [one_mul];exact Finset.mem_image_of_mem _ hq
    exact (ey _ hv _).trans (hit _ hq)
  refine ⟨m,hm,?_⟩
  unfold subtotal
  rw [Finset.sum_comm]
  refine le_trans ?_ (u.trans ?_)
  · exact le_of_eq (Finset.sum_congr rfl fun v hv => by
      simp only [localTime,time,target_height hx hy _ hv])
  · have le := Finset.sum_le_sum (s := area n j) fun v _ =>
      Threshold.cutoff_le k P.R (localTime y j t v)
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at le
    exact le

theorem low_total (ih : ∀ q < t, (G.levels hn).Good k q) (x : Z n)
    {z : Raw} (h : Interior n (area n j) z) (i : ℕ) (lt : i < j+1) :
    -subtotal G j x z t i ≤ (N n (j+1):ℤ) * rate n i * (G.levels hn).W k (t-1) := by
  have bound := Finset.sum_le_sum (s := area n j) fun _ hv =>
    old_cost G ih h hv (early x t hv lt)
  rw [Finset.sum_neg_distrib,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at bound
  exact bound

theorem debit_bound (ih : ∀ q < t, (G.levels hn).Good k q) (x : Z n)
    {out : Γ → ℕ → Slot}
    (ho : ∀ v ∈ area n j, ∀ l, (G.levels hn).E l *
        G.B (l+1) (out v (l+1)) (localTime x j t v - (plan n (l+1)).height) ≤
        (G.levels hn).W k (t-1)) (l : ℕ) :
    (G.levels hn).E l * debit G j x out t l ≤ (N n (j+1):ℤ) * (G.levels hn).W k (t-1) := by
  unfold debit
  split
  · have bound := Finset.sum_le_sum (s := area n j) fun _ hv => ho _ hv l
    rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at bound
    exact bound
  · rw [mul_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (nonneg ih (by omega))

theorem high_total (x : Z n) {z : Raw} {out : Γ → ℕ → Slot} {U : Finset Slot}
    (h : ∀ v i, j+1 ≤ i → (z (v,i)).out = {out v i} ∧
      (z (v,i)).inc = if v = 1 ∧ i = j+1 then U else ∅) (l : ℕ) (le : j ≤ l) :
    subtotal G j x z t (l+1) =
      (if l = j then ∑ a ∈ U, G.A a (t - (plan n (j+1)).height) else 0) -
      debit G j x out t l := by
  let inc (v : Γ) := ∑ a ∈ (z (v,l+1)).inc, G.A a (localTime x j t v)
  have sum : (∑ v ∈ area n j, inc v) =
      (if l = j then ∑ a ∈ U, G.A a (t - (plan n (j+1)).height) else 0) := by
    rw [Finset.sum_eq_single_of_mem 1 (target_root n (Nat.succ_pos j))]
    · unfold inc
      rw [(h 1 (l+1) (Nat.succ_le_succ le)).2]
      by_cases eq : l = j <;> simp [localTime,time,eq]
    · intro v _ ne
      simp [inc,(h v (l+1) (Nat.succ_le_succ le)).2,ne]
  rw [subtotal,debit,ite_eq_left le,← sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by
    rw [cost,(h v _ (Nat.succ_le_succ le)).1,Finset.sum_singleton]

end Charges
end Paper7.Recurrent.Game.Values