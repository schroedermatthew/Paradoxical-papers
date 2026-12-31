import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # §2. The finite local lemma inside one block

The hypothesis on independence concerns the intersection of all the
nonneighbor complements, not just each of them separately.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace LampDimension.Local

variable {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ι → Set Ω) (Γ : ι → Finset ι) {N : ℕ}

def safe (T : Finset ι) : Set Ω := {x | ∀ i ∈ T, x ∉ A i}

theorem drop (T S : Finset ι) :
    μ.real (safe A S) ≤ μ.real (safe A T) +
      ∑ i ∈ T \ S, μ.real (A i ∩ safe A S) := by
  have a : safe A S ⊆ safe A T ∪ ⋃ i ∈ T \ S, (A i ∩ safe A S) := by
    intro x h
    by_cases b : x ∈ safe A T
    · exact Or.inl b
    change ¬ ∀ i ∈ T, x ∉ A i at b
    push Not at b
    obtain ⟨i,hi,mem⟩ := b
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun m => h i m mem⟩,mem,h⟩)
  exact (measureReal_mono a).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))

theorem conditional (pos : 0 < N) (size : ∀ i, (Γ i).card ≤ N)
    (small : ∀ i, μ.real (A i) ≤ 1/(4*N))
    (indep : ∀ i S, i ∉ S → Disjoint S (Γ i) →
      μ.real (A i ∩ safe A S) = μ.real (A i)*μ.real (safe A S))
    (T : Finset ι) : ∀ i ∉ T, μ.real (A i ∩ safe A T) ≤ μ.real (safe A T)/(2*N) := by
  have p : 0 < (N:ℝ) := by exact_mod_cast pos
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro i iT
    let S := T \ Γ i
    have sub : S ⊆ T := sdiff_subset
    have bound : μ.real (safe A S) ≤ 2 * μ.real (safe A T) := by
      by_cases e : S = T
      · rw [e]
        linarith [measureReal_nonneg (μ := μ) (s := safe A T)]
      have h : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩
      have d : (T \ S).card ≤ N := by
        apply le_trans _ (size i)
        apply card_le_card
        intro j hj
        have a := mem_sdiff.mp hj
        exact by_contra fun n => a.2 (mem_sdiff.mpr ⟨a.1,n⟩)
      have b := sum_le_sum (s := T \ S) fun j hj => ih S h j (mem_sdiff.mp hj).2
      rw [sum_const,nsmul_eq_mul] at b
      have c := mul_le_mul_of_nonneg_right (show ((T \ S).card:ℝ) ≤ N by exact_mod_cast d)
        (show 0 ≤ μ.real (safe A S)/(2*N) by positivity)
      have f : (N:ℝ)*(μ.real (safe A S)/(2*N)) = μ.real (safe A S)/2 := by field_simp
      linarith [drop μ A T S]
    have mono : μ.real (A i ∩ safe A T) ≤ μ.real (A i ∩ safe A S) :=
      measureReal_mono fun _ h => ⟨h.1,fun j hj => h.2 j (sub hj)⟩
    rw [indep i S (fun m => iT (sub m)) (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)] at mono
    apply (mono.trans (mul_le_mul (small i) bound measureReal_nonneg (by positivity))).trans
    field_simp
    linarith

theorem finite_lemma (pos : 0 < N) (size : ∀ i, (Γ i).card ≤ N)
    (small : ∀ i, μ.real (A i) ≤ 1/(4*N))
    (indep : ∀ i S, i ∉ S → Disjoint S (Γ i) →
      μ.real (A i ∩ safe A S) = μ.real (A i)*μ.real (safe A S))
    (T : Finset ι) : 0 < μ.real (safe A T) := by
  induction T using Finset.induction_on with
  | empty => simp [safe]
  | @insert i S h ih =>
    have b := conditional μ A Γ pos size small indep S i h
    have c := drop μ A (insert i S) S
    rw [show insert i S \ S = {i} by ext; simp; grind,sum_singleton] at c
    have o : (1:ℝ) ≤ N := by exact_mod_cast pos
    have d : μ.real (safe A S) / (2*N) < μ.real (safe A S) := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

end LampDimension.Local
