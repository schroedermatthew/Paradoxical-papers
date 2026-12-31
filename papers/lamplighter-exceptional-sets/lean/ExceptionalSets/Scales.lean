import ExceptionalSets.Protect
import ExceptionalSets.StageCost

/-! §§4.1–4.2. Retain the marks made at all earlier precisions. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {c i : ℕ}

theorem Mark.mono {E : ℤ_[p] → ℤ_[p] → Prop} {n : ℕ}
    (h : Mark s k D) (le : n ≤ s) (sub : ∀ x y, E x y → D x y) : Mark n k E := by
  obtain ⟨u,met,hit⟩ := h
  refine ⟨u,met,fun x y t => ?_⟩
  obtain ⟨j,e⟩ := hit x y (sub x y t)
  exact ⟨j,coarser le e⟩

theorem lemma5 (u : ℤ_[p]ˣ) (b : ℤ_[p]) (near : β.val ∈ ball 2 1)
    (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1) (cv : (β.val-1).valuation = c) (i : ℕ) :
    ∃ D, Layer (normalized u β b) β c i D ∧
      ∀ j ≤ i, Mark (stage c j) (budget p c j) D := by
  induction i with
  | zero =>
    obtain ⟨E,layer,_,mark⟩ := (first_layer u β b c).protect
    exact ⟨E,layer,fun j le => by rwa [Nat.eq_zero_of_le_zero le]⟩
  | succ i ih =>
    obtain ⟨D,l,all⟩ := ih
    obtain ⟨E,layer,sub,mark⟩ := (l.next near ord cv).protect
    refine ⟨E,layer,fun j le => ?_⟩
    rcases le.eq_or_lt with eq|lt
    · rwa [eq]
    exact (all j (by omega)).mono le_rfl sub

theorem scales (u : ℤ_[p]ˣ) (b : ℤ_[p]) (near : β.val ∈ ball 2 1)
    (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1) (cv : (β.val-1).valuation = c)
    (hc : 1 ≤ c) (i : ℕ) :
    ∃ D, Layer (normalized u β b) β c i D ∧
      ∀ n ≤ i, ∃ k, Mark n k D ∧
        2*(k:ℝ) ≤ Real.exp (gaugeConst p c * Real.sqrt ((n:ℝ)+1)) := by
  obtain ⟨D,l,all⟩ := lemma5 u b near ord cv i
  refine ⟨D,l,fun n le => ?_⟩
  obtain ⟨j,hj,sj,cost⟩ := choose_stage hc (le.trans (stage_top hc _))
  exact ⟨_,(all _ hj).mono sj (fun _ _ t => t),budget_estimate hp.out.two_le cost⟩

end ExceptionalSets
