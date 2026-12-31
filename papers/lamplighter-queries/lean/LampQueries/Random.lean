import LampQueries.Truncate
import LampQueries.Ball
import LampQueries.Seed

/-! # §4. Randomized strategies with no uniform bound on termination time -/
open MeasureTheory LampQueries.Strategy
open scoped Classical
noncomputable section
namespace LampQueries.Random

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n q : ℕ} {p : X → α} {P : Ω → Strategy α}

/-- The two independent coordinates are the private seed and the bit array.
Failure to return the right answer includes a nonterminating computation. -/
def error (p : X → α) (P : Ω → Strategy α) :=
  {z : Ω × X | ¬∃ k, Run z.2 Set.univ (P z.1) k (p z.2)}

def approximates (μ : Measure Ω) (p : X → α) (P : Ω → Strategy α) :=
  (μ.prod ν).real (error p P) ≤ 1/256

/-- A terminating computation visits an address outside U exactly when
the same run cannot be performed using only U. -/
def leaves (P : Ω → Strategy α) (U : Set W) :=
  {z : Ω × X | ∃ k y, Run z.2 Set.univ (P z.1) k y ∧ ¬ Run z.2 U (P z.1) k y}

def exceeds (P : Ω → Strategy α) (q : ℕ) :=
  {z : Ω × X | ∃ k y, Run z.2 Set.univ (P z.1) k y ∧ q < k}

omit [MeasurableSpace α] in
theorem fix_seed (err : approximates μ p P) {B : Set (Ω × X)}
    (small : (μ.prod ν).real B ≤ 1/1024) :
    ∃ ω, ν.real {x | (ω,x) ∈ error p P ∪ B} ≤ η := by
  obtain ⟨ω,h⟩ := choose_seed μ (error p P ∪ B)
  refine ⟨ω,(h.trans (measureReal_union_le _ _)).trans ?_⟩
  unfold η
  unfold approximates at err
  linarith

theorem fixed (target : Hard n p) (hn : 2 ≤ n) (err : approximates μ p P)
    (F : Finset W) (small : (μ.prod ν).real (leaves P F) ≤ 1/1024) :
    (n/2:ℝ)*Real.log (n/2) ≤ Real.log F.card ∧
      ∃ x ∈ F, radius n ≤ wordLength x := by
  obtain ⟨ω,h⟩ := fix_seed err small
  obtain ⟨b,loc,y⟩ := complete (p (fun _ => false)) F (P ω)
  refine target.fixed hn ((measureReal_mono ?_).trans h) loc
  intro x hx
  change (ω,x) ∈ error p P ∪ leaves P F
  by_cases a : ∃ k, Run x Set.univ (P ω) k (p x)
  · obtain ⟨k,r⟩ := a
    exact Or.inr ⟨k,p x,r,fun t => hx (y _ _ _ t)⟩
  exact Or.inl a

theorem radius_tail (target : Hard n p) (hn : 2 ≤ n) (err : approximates μ p P) :
    1/1024 < (μ.prod ν).real (leaves P {x | (wordLength x:ℝ) < radius n}) := by
  by_contra! h
  have e : {x | (wordLength x:ℝ) < radius n} = (shortBall n : Set W) := by
    ext x
    exact (mem_shortBall x n).symm
  rw [e] at h
  obtain ⟨x,hx,ge⟩ := (fixed target hn err _ h).2
  exact (not_lt_of_ge ge) ((mem_shortBall _ _).mp hx)

theorem depth_tail (target : Hard n p) (hn : 2 ≤ n) (err : approximates μ p P)
    (pos : 0 < q) (short : 2^18*(q:ℝ)^4 < ((n:ℝ)/2)^((n:ℝ)/2)) :
    1/1024 < (μ.prod ν).real (exceeds P q) := by
  by_contra! h
  obtain ⟨ω,v⟩ := fix_seed err h
  let d := p (fun _ => false)
  obtain ⟨F,c,tree⟩ := cut_tree d q (P ω)
  refine short.not_ge (target.depth hn pos ((measureReal_mono ?_).trans v) tree)
  intro x hx
  change (ω,x) ∈ error p P ∪ exceeds P q
  by_cases a : ∃ k, Run x Set.univ (P ω) k (p x)
  · obtain ⟨k,r⟩ := a
    exact Or.inr ⟨k,p x,r,lt_of_not_ge (fun le => hx (r.capped d le))⟩
  exact Or.inl a

end LampQueries.Random
