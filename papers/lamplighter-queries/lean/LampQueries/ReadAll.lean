import LampQueries.Costs

/-! # Corollary 2. A deterministic strategy querying the entire finite set -/
open LampQueries.Strategy MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LampQueries
variable {α : Type}

def scan (p : X → α) : List W → X → Strategy α
  | [], y, _ => .inl (p y)
  | i::_, _, [] => .inr i
  | i::w, y, b::r => scan p w (Function.update y i b) r

theorem scan_run (p : X → α) (w : List W) (x y : X) :
    Run x w.toFinset (scan p w y) w.length (p (patch w.toFinset y x)) := by
  induction w generalizing y with
  | nil =>
    have e : patch (∅ : Finset W) y x = y := by funext j; simp [patch]
    simp only [List.toFinset_nil,e]
    exact .stop rfl
  | cons i w ih =>
    apply Run.read (i := i) (by rfl) (by simp)
    have e : after (scan p (i::w) y) (x i) = scan p w (Function.update y i (x i)) := by
      funext r; rfl
    have b : patch (i::w).toFinset y x = patch w.toFinset (Function.update y i (x i)) x := by
      funext j
      by_cases m : j = i
      · subst j; simp [patch]
      simp [patch,m]
    rw [e,b]
    exact (ih _).enlarge (by simp)

namespace Random
variable {F : Finset W} {p : X → α}

def allBits (F : Finset W) (p : X → α) (_ : Unit) : Strategy α :=
  scan p F.toList (fun _ => false)

theorem all_run (h : Reads F p) (ω : Unit) (x : X) :
    Run x F (allBits F p ω) F.card (p x) := by
  have r := scan_run p F.toList x (fun _ => false)
  rw [Finset.toList_toFinset,Finset.length_toList] at r
  rwa [h _ x (fun i hi => by simp [patch,hi])] at r

structure Valid {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : X → α)
    (P : Ω → Strategy α) : Prop where
  chooses : Chooses P
  terminates : ∀ᵐ z ∂μ.prod ν, finished P z
  accurate : approximates μ p P

theorem all_valid (h : Reads F p) : Valid (Measure.dirac ()) p (allBits F p) := by
  constructor
  · exact fun _ _ => (Set.toFinite _).measurableSet
  · exact Filter.Eventually.of_forall fun z =>
      ⟨_,_,(all_run h z.1 z.2).enlarge (Set.subset_univ _)⟩
  have e : error p (allBits F p) = ∅ := by
    ext z
    exact iff_of_false (fun b => b ⟨_,(all_run h z.1 z.2).enlarge (Set.subset_univ _)⟩)
      (Set.notMem_empty _)
  simp [approximates,e]

theorem all_fixed (h : Reads F p) : leaves (allBits F p) F = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨k,u,r,e⟩
  have a := all_run h z.1 z.2
  rw [r.steps a,r.unique a] at e
  exact e a

theorem all_q (h : Reads F p) :
    (∫⁻ z, Q (allBits F p) z ∂(Measure.dirac ()).prod ν) ≤ ENNReal.ofReal F.card := by
  have e (z : Unit × X) : Q (allBits F p) z = F.card := cost_Q (all_run h z.1 z.2)
  simp [e]

theorem all_r (h : Reads F p) {b : ℝ} (e : ∀ v ∈ F, (wordLength v:ℝ) ≤ b) :
    (∫⁻ z, R (allBits F p) z ∂(Measure.dirac ()).prod ν) ≤ ENNReal.ofReal b := by
  apply le_trans (b := ∫⁻ _z : Unit × X, ENNReal.ofReal b ∂(Measure.dirac ()).prod ν)
  · exact lintegral_mono fun z => cost_R (all_run h z.1 z.2) e
  simp

end Random
end LampQueries
