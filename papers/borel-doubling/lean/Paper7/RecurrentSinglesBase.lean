import Paper7.RecurrentCorrection
import Paper7.RecurrentBudget
import Paper7.RecurrentSingle

/-!
# Paper 7, §§6.5–7.1. Pairs and the threshold parameters

Use one unit of slack in the cutoff. The outgoing correction at the
base reads the blank game at q+1, even when the incoming game at q
already vanishes. Increasing the threshold radius weakens the bound.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

def pair (i m : ℕ) (q : ℤ) : Threshold.Pair where
  A b := G.A (m,b) q
  B b := G.B i (m,b) q
  equal := by simp only [A,B,u,Bool.false_eq_true,ite_false,ite_true]; omega

def basePairs (q : ℤ) (a : Threshold.Palette n) := G.pair 0 a.val q

def upperPairs (j : ℕ) (q : ℤ) (a : Fin (plan n (j+1)).width) :=
  G.pair (j+1) ((plan n (j+1)).start + a.val) q

abbrev levels (hn : 2 ≤ n) := parameters hn G.basePairs G.upperPairs

theorem low_u (a : Slot) {t : ℤ} (ht : t < -(P.R : ℤ)) : G.u a t = 0 := by
  simp [u,(G.low (a.1,true) _ ht).2]

theorem low_pair (i m : ℕ) (q : ℤ) (h : q + (plan n i).height < -(P.R : ℤ)) :
    (G.pair i m q).v = 0 ∧ (G.pair i m q).w = 0 := by
  have ht : q < -(P.R : ℤ) := by omega
  have a (b : Bool) : G.A (m,b) q = 0 := by
    rw [A,(G.low _ _ ht).1,G.low_u _ ht,sub_zero]
  have b (b : Bool) : G.B i (m,b) q = 0 := by
    rw [B,(G.low _ _ ht).1,G.low_u _ h,sub_zero]
  simp [Threshold.Pair.v,Threshold.Pair.w,pair,a,b]

theorem levels_low (hn : 2 ≤ n) (t : ℤ) (ht : t < -((P.R+1 : ℕ) : ℤ)) :
    (G.levels hn).ZeroAt t := by
  constructor
  · intro i
    apply G.low_pair 0 i.val t
    rw [plan_zero]
    change t + ((1 : ℕ) : ℤ) < _
    omega
  · intro j i
    apply G.low_pair (j+1) _ (t - (plan n (j+1)).height)
    omega

theorem high_A (a : Slot) (t : ℤ) (ht : (P.R : ℤ) ≤ t) : G.A a t = G.A a P.R := by
  simp only [A,u,(G.high a _ ht).1,(G.high (a.1,true) _ ht).2]

theorem levels_high (hn : 2 ≤ n) (i : Threshold.Palette n) :
    (G.levels hn).V (((P.R+1 : ℕ) : ℤ)+1) i = (G.levels hn).V (P.R+1 : ℕ) i := by
  have e (t : ℤ) (h : (P.R : ℤ) ≤ t) :
      (G.levels hn).V t i = (G.levels hn).V P.R i := by
    change (G.pair 0 i.val t).v = (G.pair 0 i.val P.R).v
    simp only [pair,Threshold.Pair.v,G.high_A _ _ h]
  exact (e _ (by omega)).trans (e _ (by omega)).symm

theorem cutoff_succ (k R : ℕ) (t : ℤ) :
    Threshold.cutoff k R t ≤ Threshold.cutoff k (R+1) t := by
  unfold Threshold.cutoff
  split_ifs <;> omega

end Paper7.Recurrent.Game.Values
