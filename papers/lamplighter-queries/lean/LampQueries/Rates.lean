import LampQueries.Optima
import LampQueries.Estimates

/-! # Corollary 2. Bounds for every admissible algorithm and for both infima -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries.Asymptotic
open Random

variable {α : Type} [MeasurableSpace α] [Countable α] {task : (X → α) → Prop}
    {δ b : ℝ} {m : Model} (pos : 0 < δ) (small : δ ≤ 1/67108864)
    (hard : ∀ p, task p → Hard (n δ) p)
include pos small hard

theorem every_radius (h : b ∈ feasible task m .radius) : (1/274877906944:ℝ)/δ^2 ≤ b := by
  obtain ⟨pb,p,t,Ω,space,μ,prob,P,a,c⟩ := h
  have large := (sizes pos small).1
  apply lower_radius pos small
  cases m with
  | random => exact radius_bill large (hard p t) a.chooses a.accurate pb c
  | fixed =>
    obtain ⟨F,hF,cost⟩ := c
    have s : (μ.prod ν).real (leaves P F) ≤ 1/1024 := by simp [measureReal_def,hF]
    obtain ⟨i,hi,le⟩ := (Random.fixed (hard p t) (by omega) a.accurate F s).2
    linarith [cost i hi]

theorem every_count (h : b ∈ feasible task m .count) :
    logScale δ / 131072 ≤ Real.log (1+b) := by
  obtain ⟨pb,p,t,Ω,space,μ,prob,P,a,c⟩ := h
  have large := (sizes pos small).1
  cases m with
  | random =>
    exact lower_query pos small pb (query_bill large (hard p t) a.chooses a.accurate pb c)
  | fixed =>
    obtain ⟨F,hF,cost⟩ := c
    have s : (μ.prod ν).real (leaves P F) ≤ 1/1024 := by simp [measureReal_def,hF]
    obtain ⟨logF,i,hi,_⟩ := Random.fixed (hard p t) (by omega) a.accurate F s
    have fp : 0 < (F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from ⟨i,hi⟩)
    apply le_trans _ (Real.log_le_log fp (by linarith : (F.card:ℝ) ≤ 1+b))
    obtain ⟨z,le,g⟩ := logs pos small
    have x : 0 ≤ (n δ:ℝ)/2*Real.log ((n δ:ℝ)/2) :=
      mul_nonneg (by positivity) (z.trans le)
    linarith

def Rates (task : (X → α) → Prop) (δ : ℝ) :=
  ∀ m : Model,
    ((1/274877906944:ℝ)/δ^2 ≤ optimum task m .radius ∧
      optimum task m .radius ≤ 2352/δ^2) ∧
    (logScale δ/131072 ≤ Real.log (1+optimum task m .count) ∧
      Real.log (1+optimum task m .count) ≤ 97*logScale δ)

theorem rates {F : Finset W} {p : X → α} (ok : task p) (loc : Reads F p)
    (logF : Real.log F.card ≤ 48/δ * Real.log (2/δ))
    (cost : ∀ v ∈ F, (wordLength v:ℝ) ≤ 2352/δ^2) : Rates task δ := by
  intro mode
  obtain ⟨hr,hq⟩ := realizes mode ok loc (by positivity) cost
  obtain ⟨a,b⟩ := optimal hq
  refine ⟨⟨le_csInf ⟨_,hr⟩ (fun _ c => every_radius pos small hard c),(optimal hr).2⟩,?_,?_⟩
  · rw [← Real.exp_le_exp,Real.exp_log (by positivity),add_comm,← sub_le_iff_le_add]
    refine le_csInf ⟨_,hq⟩ fun u c => ?_
    rw [sub_le_iff_le_add,add_comm]
    have e := every_count pos small hard c
    have z := c.1
    exact (Real.exp_le_exp.mpr e).trans_eq (Real.exp_log (by positivity))
  exact (Real.log_le_log (by positivity) (add_le_add le_rfl b)).trans (upper_query pos small _ logF)

end LampQueries.Asymptotic
