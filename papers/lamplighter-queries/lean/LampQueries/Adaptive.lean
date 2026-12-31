import LampQueries.Positions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # §4. Frequently queried addresses and the adaptive counting obstruction -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries

def threshold (q : ℕ) : ℝ := 1 / (2^18*(q:ℝ)^2)

def frequent (q : ℕ) (F : Finset W) (d : W → ℝ) :=
  F.filter fun v => threshold q ≤ d v

theorem frequent_card {q : ℕ} (hq : 0 < q) (F : Finset W) (d : W → ℝ)
    (d0 : ∀ v, 0 ≤ d v) (sum : ∑ v ∈ F, d v ≤ q) :
    (frequent q F d).card ≤ 2^18*q^3 := by
  let J := frequent q F d
  have h : ∑ _v ∈ J, threshold q ≤ (q:ℝ) := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (show J ⊆ F from filter_subset _ _) (fun v _ _ => d0 v)).trans sum)
    exact sum_le_sum fun _ e => (mem_filter.mp e).2
  rw [sum_const,nsmul_eq_mul,threshold,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  have b : (J.card:ℝ) ≤ 2^18*(q:ℝ)^3 := by linarith
  exact_mod_cast b

theorem exists_at {α β γ : Type} [Fintype α] {g : α → β} {S : α → γ}
    {s : γ} {x : β} (h : x ∈ Law.possibilities g S s) : ∃ i, S i = s ∧ g i = x := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact ⟨i,(mem_filter.mp hi).2,e⟩

/-- At fixed shape S each hit has the form g = i s⁻¹. -/
theorem shape_card {α : Type} [Fintype α] {g : α → W} {S : α → Finset W}
    {q : ℕ} (J : Finset W) (small : J.card ≤ 2^18*q^3) (size : ∀ i, (S i).card ≤ q)
    (hits : ∀ i, ∃ s ∈ S i, g i * s ∈ J) (T : Finset W) :
    (Law.possibilities g S T).card ≤ 2^18*q^4 := by
  by_cases e : ∃ i, S i = T
  · obtain ⟨i,rfl⟩ := e
    let loc := fun z : W × W => z.1*z.2⁻¹
    have sub : Law.possibilities g S (S i) ⊆ (J ×ˢ S i).image loc := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := exists_at hx
      obtain ⟨s,hs,hit⟩ := hits j
      rw [hj] at hs
      exact mem_image.mpr ⟨(g j * s,s),mem_product.mpr ⟨hit,hs⟩,by simp [loc]⟩
    apply le_trans (card_le_card sub) (card_image_le.trans ?_)
    rw [card_product]
    exact (Nat.mul_le_mul small (size i)).trans_eq (by ring)
  · push Not at e
    simp [Law.possibilities,e]

/-- Theorem 1(2), the deterministic obstruction after conditioning on a hit.
No assumption on the number of distinct shapes is used. -/
theorem adaptive_obstruction {α : Type} [Fintype α] {p : Law α}
    {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    {S : α → Finset W} {g : α → W} (h : p.Near n S g)
    (J : Finset W) (small : J.card ≤ 2^18*q^3) (size : ∀ i, (S i).card ≤ q)
    (hits : ∀ i, ∃ s ∈ S i, g i * s ∈ J) :
    ((n:ℝ)/2)^((n:ℝ)/2) ≤ 2^18*(q:ℝ)^4 := by
  have a := h.positions hn _ (by positivity) (shape_card J small size hits)
  push_cast at a
  have npos : 0 < (n:ℝ) := by positivity
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity)]
  norm_num at a ⊢
  exact a

/-- The final two inequalities of Lemma 6 after resampling.
The energy estimate is used also when the projection has norm zero. -/
theorem miss_bound {q : ℕ} (hq : 0 < q) {W V energy : ℝ}
    (v : 0.99 ≤ V) (tele : W^2 ≤ q * energy)
    (step : energy ≤ 2*q*threshold q*W) :
    W ≤ 1/2^17 ∧ W/V < 1/250 := by
  have qp : 0 < (q : ℝ) := by positivity
  have small : W ≤ 1/2^17 := by
    have h := tele.trans (mul_le_mul_of_nonneg_left step qp.le)
    have e : (q:ℝ) * (2*q*threshold q*W) = W/2^17 := by
      unfold threshold
      field_simp
    rw [e] at h
    by_contra! bad
    nlinarith
  exact ⟨small,(div_lt_iff₀ (by linarith : 0 < V)).mpr (by linarith)⟩

end LampQueries
