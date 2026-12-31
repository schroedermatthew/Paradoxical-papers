import ExceptionalSets.Charge
import ExceptionalSets.Hit
import ExceptionalSets.CountableGauge

/-! §4.2. A mixed-precision cover must pay at least one unit of gauge cost. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

theorem charge_bound {ι : Type} [Fintype ι] {n k : ι → ℕ} {N : ℕ}
    (le : ∀ i, n i ≤ N) (C : ℝ)
    (cost : ∀ i, 2*(k i:ℝ) ≤ Real.exp (C * Real.sqrt ((n i:ℝ)+1)))
    (count : p^N ≤ ∑ i, 2*k i*p^(N-n i)) :
    1 ≤ ∑ i, (p:ℝ)^(-(n i:ℤ)) * Real.exp (C * Real.sqrt ((n i:ℝ)+1)) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have h : (p:ℝ)^N ≤ ∑ i, 2*(k i:ℝ)*(p:ℝ)^(N-n i) := by exact_mod_cast count
  apply le_of_mul_le_mul_right _ (pow_pos pp N)
  rw [one_mul,Finset.sum_mul]
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [zpow_neg,zpow_natCast,mul_comm _ (Real.exp _),mul_assoc (Real.exp _),
    inv_mul_eq_div,div_eq_mul_inv,← pow_sub₀ _ pp.ne' (le i)]
  exact mul_le_mul_of_nonneg_right (cost i) (by positivity)

theorem lemma6_finite (u β : ℤ_[p]ˣ) (b : ℤ_[p]) (Y : Set ℤ_[p])
    (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1) (near : β.val ∈ ball 2 1)
    (blocks : Blocks (normalized u β b) Y)
    (ι : Type) [Fintype ι] (n : ι → ℕ) (x : ι → ℤ_[p])
    (cover : Y ⊆ ⋃ i, ball (n i) (x i)) :
    1 ≤ ∑ i, (p:ℝ)^(-(n i:ℤ)) *
      Real.exp (gaugeConst p (β.val-1).valuation * Real.sqrt ((n i:ℝ)+1)) := by
  let c := (β.val-1).valuation
  have ne : β.val-1 ≠ 0 := sub_ne_zero.mpr fun e =>
    ord 1 one_pos (by rw [pow_one]; exact Units.ext e)
  have hc : 1 ≤ c := le_trans (by decide : 1 ≤ 2) (val_ge_two near ne)
  let N := Finset.univ.sup n + 1
  have le (i) : n i ≤ N := (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (Nat.le_succ _)
  obtain ⟨D,l,marks⟩ := scales u b near ord rfl hc N
  choose k mk cost using fun i => marks (n i) (le i)
  choose v met hit using mk
  apply charge_bound le _ cost
  apply charge_cards N n k x v le met
  intro y
  have pos : 1 ≤ stage c N := le_trans (Nat.succ_pos _) (stage_top hc _)
  obtain ⟨z,hy,t,d,h⟩ := l.hit pos blocks y
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hy)
  obtain ⟨j,hj⟩ := hit i y t d
  have sub := coarser ((le i).trans (stage_top hc N)) h
  refine ⟨i,j,?_⟩
  rw [← same_ball hi,same_ball sub,same_ball hj]
  exact rfl

theorem lemma6 (u β : ℤ_[p]ˣ) (b : ℤ_[p]) (Y : Set ℤ_[p])
    (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1) (near : β.val ∈ ball 2 1)
    (comp : IsCompact Y) (blocks : Blocks (normalized u β b) Y) :
    CoverCost Y (gaugeConst p (β.val-1).valuation) 1 :=
  coverCost_of_compact comp (lemma6_finite u β b Y ord near blocks)

end ExceptionalSets
