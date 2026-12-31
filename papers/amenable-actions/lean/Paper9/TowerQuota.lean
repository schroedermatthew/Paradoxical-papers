import Paper9.TowerColumns

/-! Use ceil(-s/(k+1)) slots when s<0. Each can absorb a
positive column of score k+1, and the remaining score will be
at most k. Choose the slots clopenly. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

def quota (k : ℕ) (s : ℤ) := ((-s).toNat + k) / (k+1)

lemma quota_zero {s : ℤ} (k : ℕ) (h : 0 ≤ s) : quota k s = 0 := by
  unfold quota
  rw [show (-s).toNat = 0 by omega,zero_add,Nat.div_eq_of_lt (Nat.lt_succ_self k)]

lemma quota_le (s : ℤ) (k : ℕ) : quota k s ≤ (-s).toNat := by
  let u := (-s).toNat
  by_contra! no
  have q : u+1 ≤ (u+k)/(k+1) := no
  have r := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp q
  rw [Nat.add_mul,one_mul,Nat.mul_succ] at r
  omega

lemma quota_bounds {s : ℤ} (k : ℕ) (h : s < 0) :
    0 ≤ s + (↑(k+1 : ℕ) : ℤ) * quota k s ∧ s + (↑(k+1 : ℕ) : ℤ) * quota k s ≤ k := by
  rw [← Nat.cast_mul]
  have r := Nat.div_add_mod ((-s).toNat+k) (k+1)
  have m := Nat.mod_lt ((-s).toNat+k) (show 0 < k+1 from Nat.succ_pos k)
  unfold quota
  omega

namespace Columns
variable (d : Columns G X) [CompactSpace X] [TotallyDisconnectedSpace X] [Nonempty X]

lemma slots (a : IsClopen A) (b : IsClopen B) (k : ℕ) :
    ∃ P : Set X, IsClopen P ∧ ∀ x, qty d.T x P = quota k (d.score A B x) := by
  choose H cl cnt using fun n => select_qty d.t.tower (fun j => min n j) (fun _ => min_le_right ..)
  let m (x) := quota k (d.score A B x)
  refine ⟨{x | x ∈ H (m x)},clopen_of_near ?_,fun x => ?_⟩
  · intro x
    filter_upwards [d.score_lc a b x,near_mem (cl (m x)) x] with z h q
    simpa only [m,h] using q
  have eq : fiber d.T x ∩ {z | z ∈ H (m z)} = fiber d.T x ∩ H (m x) := by
    ext z
    exact and_congr_right fun h => by simp only [mem_ofPred_eq,m,d.score_same (A := A) (B := B) h]
  have u := (d.score_bound (A := A) (B := B) x).1
  have le : m x ≤ (fiber d.T x).ncard := by
    unfold height at u
    exact (quota_le _ _).trans (by omega)
  unfold qty
  rw [eq]
  exact (cnt (m x) x).trans (min_eq_left le)

end Columns
end Paper9.Tower
