import LampDimension.Contenders

/-! # §3. Every truncated winner in the smaller ball is a contender -/

open Finset
open scoped Classical
noncomputable section
namespace LampDimension.Delays

variable {Z : Type*}

/-- Maximality of the capped score at a point whose distances to the
centers are e. The conclusion is independent of the tie-breaking order. -/
def Wins (r : ℕ) (D e : Z → ℕ) (i : Z) :=
  ∀ j, min (D j) r + e i ≤ min (D i) r + e j

theorem winner_near {r : ℕ} {D e : Z → ℕ} {i : Z} (winner : Wins r D e i)
    (net : ∃ j, e j ≤ r) : e i ≤ 2*r := by
  obtain ⟨j,hj⟩ := net
  have h := winner j
  omega

/-- Lemma 2. The centers in a single horizontal orbit can form an infinite
set Z. Only T, the radius-3r test, is required to be finite. The first
conclusion uses the independent product law of §3 on T. In the second,
d and e are distances from y and y' respectively. -/
theorem lemma2 {r s : ℕ} (sr : s ≤ r) {β : ℝ} (pos : 0 < β)
    (d : Z → ℕ) (T : Finset Z) (exactBall : ∀ i, i ∈ T ↔ d i ≤ 3*r) :
    let J := contenders s (fun z : T => d z.val)
    HasSum (mass β : (T → ℕ) → ℝ) 1 ∧
    Summable (fun D => mass β D * (J D).card) ∧
    (∑' D, mass β D * (J D).card) ≤ Real.exp (β*(2*s+1)) ∧
    ∀ D : Z → ℕ, (∀ i ∈ T, D i ≤ r) →
      ∀ e : Z → ℕ, (∀ i, d i ≤ e i + s ∧ e i ≤ d i + s) → (∃ j, e j ≤ r) →
      ∀ i, Wins r D e i → ∃ h : i ∈ T, (⟨i,h⟩ : T) ∈ J (fun z => D z.val) := by
  have a := expectation pos s (fun z : T => d z.val)
  refine ⟨total pos,a.1,a.2,?_⟩
  intro D bounded e near net i winner
  have h : i ∈ T := (exactBall i).mpr (by
    have hi := near i
    have w := winner_near winner net
    omega)
  refine ⟨h,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro j
  change D j.val + d i ≤ D i + d j.val + 2*s
  have wi := winner j.val
  have hi := bounded i h
  have hj := bounded j.val j.property
  have a := near i
  have b := near j.val
  omega

end LampDimension.Delays
