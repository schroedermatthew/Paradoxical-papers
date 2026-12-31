import LampDimension.BuildList

/-! §4. A uniform upper bound on the number of families and their diameters. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}

def ConclusionB (X : Type) [MulAction W X] [MeasurableSpace X] (C : ℝ) :=
  ∀ s : ℕ, 0 < s → ∃ M D : ℕ, 0 < M ∧ M ≤ C*(s:ℝ)^2*Real.log (s+1) ∧ D ≤ C*(s:ℝ)^2 ∧
    ∃ (R : Fin M → Setoid X) (A : Fin M → Set X),
      (∀ i, Measurable fun z : X × X => (R i).r z.1 z.2) ∧
      (∀ x, ∃ i, x ∈ A i) ∧
      ∀ i, MeasurableSet (A i) ∧ Separated s (A i) (R i) ∧ BoundedCell D (R i)

theorem specialize {X : Type} [MulAction W X] [MeasurableSpace X]
    [MeasurableConstSMul W X] {C : ℝ} (cp : 0 < C)
    (a : ConclusionA X C) : ConclusionB X (16*C) := by
  intro s hs
  obtain ⟨M,G,D,pm,size,diam,_,R,q,rel,_,_,bd,good⟩ :=
    a s (1/2) hs (by norm_num) le_rfl
  have non : Nonempty (Fin M) := ⟨⟨0,pm⟩⟩
  have ok (x) : (1-(1/2:ℝ))*Fintype.card (Fin M) ≤ number (fun i => Holds s (R i) x) := by
    rw [Fintype.card_fin]
    exact (good x).trans (number_mono fun _ h => h.1)
  obtain ⟨A,total,rest⟩ := cover_of_list (by norm_num : (1/2:ℝ)<1) R rel bd ok
  refine ⟨M,D,pm,size.trans ?_,diam.trans ?_,R,A,rel,total,rest⟩
  · have le : Real.log ((s:ℝ)/(1/2)+1) ≤ 2*Real.log ((s:ℝ)+1) := by
      rw [← show ((2:ℕ):ℝ) = 2 by norm_num,← Real.log_pow]
      exact Real.log_le_log (by positivity) (by nlinarith)
    convert mul_le_mul_of_nonneg_left le
      (show 0 ≤ C*(1/2:ℝ)⁻¹*((s:ℝ)/(1/2))^2 by positivity) using 1
    ring
  nlinarith [mul_nonneg cp.le (sq_nonneg (s:ℝ))]

end LampDimension.Routes
