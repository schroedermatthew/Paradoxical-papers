import LampQueries.Cyclic
import LampQueries.Ranks
import LampQueries.Sampling

/-! # §2. One common reduction for all three target alphabets -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries
variable {α : Type} [MeasurableSpace α] {n m : ℕ} {δ : ℝ}

def Hard (n : ℕ) (p : X → α) := ∃ code : α → ℂ,
  ∀ b : X → α, Measurable b → ν.real {x | b x ≠ p x} ≤ η → Test (code ∘ b) n

theorem Cyclic.hard {p : X → Fin m} (h : Cyclic p δ) (hm : 2 ≤ m)
    (pos : 0 < δ) (hn : n = ⌊1/(2048*δ)⌋₊) (large : 4 ≤ n) : Hard n p :=
  ⟨phase,fun _ mb e => (lemma3_cyclic hm h pos hn large mb e).test pos hn⟩

def predBit (k : ℤ) (z : ℤ) : Bool := decide (k < z)

theorem Rank.hard {u : X → ℤ} (h : Rank u δ)
    (pos : 0 < δ) (hn : n = ⌊1/(2048*δ)⌋₊) (large : 4 ≤ n) :
    Hard n u ∧ ∃ k, |ν.real (upper u k)-1/2| ≤ δ/2 ∧ Hard n (predBit k ∘ u) := by
  obtain ⟨k,bal,bit,full⟩ := lemma3_rank h pos hn large
  let code := fun b : Bool => if b then (1:ℂ) else -1
  refine ⟨⟨code ∘ predBit k,fun b mb e => ?_⟩,k,bal,code,fun b mb e => ?_⟩
  · have eq : (code ∘ predBit k) ∘ b = sign (upper b k) := by
      funext x
      by_cases c : k < b x <;> simp [sign,upper,code,predBit,c]
    rw [eq]
    exact (full b mb e).test pos hn
  let A := {x | b x = true}
  have eq : code ∘ b = sign A := by
    funext x
    by_cases c : b x = true <;> simp [code,A,sign,c]
  rw [eq]
  apply Precise.test _ pos hn
  apply bit A (mb (measurableSet_singleton true))
  refine (measureReal_mono ?_).trans e
  intro x hx p
  exact hx (by simp [A,p,predBit,upper])

theorem Hard.fixed {p b : X → α} {F : Finset W} (h : Hard n p)
    (hn : 2 ≤ n) (err : ν.real {x | b x ≠ p x} ≤ η) (locality : Reads F b) :
    (n/2:ℝ)*Real.log (n/2) ≤ Real.log F.card ∧
      ∃ x ∈ F, 3*n*((n:ℝ)-1)/16 ≤ wordLength x := by
  obtain ⟨code,test⟩ := h
  exact deterministic hn (test b locality.measurable err) (locality.comp code)

end LampQueries
