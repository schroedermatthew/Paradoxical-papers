import Weiss.Base
import Mathlib.Algebra.Order.Ring.GeomSum

/-! # Choosing one error tolerance for all list lengths -/
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

open FOne
namespace Walk
variable {G : Type*} [Group G] {S T : Finset G}

/-- Symmetric test domain. The two copies of T allow reversal in a
noncommutative group. -/
def domain (S T : Finset G) (N : ℕ) := T * S^N * T

theorem sym_domain (hs : SymmMoves S) (ht : SymmMoves T) (N : ℕ) :
    SymmMoves (domain S T N) := by
  constructor
  · simpa [domain] using mul_mem_mul (mul_mem_mul ht.1 (hs.pow N).1) ht.1
  · intro g hg
    obtain ⟨v,hv,t,hvt,rfl⟩ := mem_mul.mp hg
    obtain ⟨t',ht',w,hw,rfl⟩ := mem_mul.mp hv
    simpa [domain, mul_assoc] using
      mul_mem_mul (mul_mem_mul (ht.2 t hvt) ((hs.pow N).2 w hw)) (ht.2 t' ht')

/-- First choose the reciprocal error b. Only afterwards does T become
available. A single K suffices for every number of slots. -/
theorem choose_error (S : Finset G) (A H : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ T : Finset G, ∃ K : ℕ, 0 < K ∧
      ∃ p : ℝ, 0 ≤ p ∧
        4 * (((domain S T (K*(A+1))) * (domain S T (K*(A+1)))).card : ℝ) * p < 1 ∧
        (S.card + (H : ℝ))^(K*(A+1)) * (1 / (b:ℝ))^K ≤ p^2 := by
  let W := S.card + H + 5
  let b := (W^(A+1))^20
  refine ⟨b, by dsimp [b,W]; positivity, ?_⟩
  intro T
  let K := T.card + 1
  let N := K*(A+1)
  let U := domain S T N
  let V := W^N
  have hN : 1 ≤ N := by dsimp [N,K]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hW : 5 ≤ W := by unfold W; omega
  have hvw : W ≤ V := by
    calc
      W = W^1 := (pow_one _).symm
      _ ≤ V := Nat.pow_le_pow_right (by omega) hN
  have hv : 5 ≤ V := hW.trans hvw
  have ht : T.card ≤ V := by
    calc
      T.card ≤ N := by
        dsimp [N,K]; nlinarith
      _ ≤ 2^N := (Nat.lt_two_pow_self).le
      _ ≤ V := Nat.pow_le_pow_left (by omega) N
  have hs : (S^N).card ≤ V := by
    exact (card_pow_le (s:=S) (n:=N)).trans
      (Nat.pow_le_pow_left (show S.card ≤ W by unfold W; omega) _)
  have hu : U.card ≤ V^3 := by
    calc
      U.card ≤ (T.card * (S^N).card) * T.card :=
        card_mul_le.trans (Nat.mul_le_mul_right _ card_mul_le)
      _ ≤ (V * V) * V := Nat.mul_le_mul (Nat.mul_le_mul ht hs) ht
      _ = V^3 := by ring
  have hm : (U * U).card ≤ V^6 := by
    refine card_mul_le.trans ((Nat.mul_le_mul hu hu).trans_eq ?_)
    rw [← pow_add]
  have hb : b^K = V^20 := by
    unfold b V N
    simp only [← pow_mul]; congr 1; ring
  let v := (V : ℝ)
  have hv' : 5 ≤ v := by unfold v; exact_mod_cast hv
  have hp : 0 < v := by linarith
  refine ⟨K, Nat.succ_pos _,1/v^8,by positivity,?_,?_⟩
  · have hm' : ((U * U).card : ℝ) ≤ v^6 := by unfold v; exact_mod_cast hm
    change 4 * ((U*U).card : ℝ) * (1/v^8) < 1
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity : 0 < v^8), one_mul]
    calc
      _ ≤ 4 * v^6 := by gcongr
      _ < v^2 * v^6 := by gcongr; nlinarith
      _ = v^8 := by ring
  · have hb' : (b:ℝ)^K = v^20 := by unfold v; exact_mod_cast hb
    have hn : ((S.card:ℝ) + H)^N ≤ v := by
      unfold v
      exact_mod_cast Nat.pow_le_pow_left (show S.card + H ≤ W by unfold W; omega) N
    change ((S.card:ℝ) + H)^N * (1/(b:ℝ))^K ≤ (1/v^8)^2
    rw [div_pow,one_pow,hb',← mul_div_assoc,mul_one,div_pow,one_pow,← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ v * v^(8*2) := by gcongr
      _ = v^17 := by ring
      _ ≤ v^20 := pow_le_pow_right₀ (by linarith) (by decide)

end Walk
end Weiss
