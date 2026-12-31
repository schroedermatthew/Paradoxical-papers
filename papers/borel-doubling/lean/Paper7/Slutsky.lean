import Paper7.Probability

/-!
# Paper 7, §2.2. The comparison with Slutsky

We state the field parts of [Slu26, Lemma 3.2 and Theorem 4.1] as explicit
external hypotheses. Neither is assumed by the main results of Paper 7.
The setting below includes the σ-compact case of the source.
-/

noncomputable section

open Set MeasureTheory

namespace Paper7.Slutsky

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- Definition 2.9 in [Slu26], with the unit ball of bounded Borel tests
of Definition 2.2. The comparison against every smaller number avoids
assuming the supremum is attained. -/
def Gap (S : Finset (X ≃ₜ X)) (m : Measure X) (δ : ℝ) : Prop :=
  ∀ ν : Measure X, IsProbabilityMeasure ν →
    (∃ N : Set X, MeasurableSet N ∧ m N = 0 ∧ ν Nᶜ = 0) →
    ∃ s : S, ∀ a : ℝ, a < δ → ∃ f : X → ℝ, Measurable f ∧
      (∀ x, |f x| ≤ 1) ∧ a < |(∫ x, f (s.val x) ∂ν) - ∫ x, f x ∂ν|

/-- Quasi-invariance on the symmetric generators. -/
def QuasiInvariant (S : Finset (X ≃ₜ X)) (m : Measure X) : Prop :=
  ∀ s : S, ∀ A : Set X, MeasurableSet A → (m A = 0 ↔ m (s.val ⁻¹' A) = 0)

/-- The incoming term uses the inverse homeomorphism of the same label. -/
def divergence (S : Finset (X ≃ₜ X)) (F : S → X → ℝ) (x : X) : ℝ :=
  ∑ s : S, (F s x - F s (s.val.symm x))

/-- Shared hypotheses for the two cited results, excluding quasi-invariance. -/
structure System (S : Finset (X ≃ₜ X)) (m : Measure X) (δ : ℝ) : Prop where
  nonempty : S.Nonempty
  symmetric : ∀ s : S, s.val.symm ∈ S
  finite : ∀ K : Set X, IsCompact K → m K ≠ ⊤
  positive : 0 < δ
  gap : Gap S m δ

/-- External input, Lemma 3.2. A bound by a summable family of constants
expresses the sum of the component supremum norms without a choice of suprema. -/
def CompactInput (X : Type) [TopologicalSpace X] [MeasurableSpace X] : Prop :=
  ∀ [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SigmaCompactSpace X]
    (S : Finset (X ≃ₜ X)) (m : Measure X) (δ : ℝ), System S m δ →
    ∀ K : Set X, IsCompact K → m K = 0 →
    ∃ (c : S → X → ℝ) (b : S → ℝ), (∀ s, Continuous (c s)) ∧
      (∀ s, 0 ≤ b s) ∧ (∀ s x, c s x ∈ Icc 0 (b s)) ∧
      (∑ s, b s) < 4 / δ ∧ ∀ x ∈ K, 1 < divergence S c x

/-- External input, the certificate clause of Theorem 4.1. -/
def BorelInput (X : Type) [TopologicalSpace X] [MeasurableSpace X] : Prop :=
  ∀ [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SigmaCompactSpace X]
    (S : Finset (X ≃ₜ X)) (m : Measure X) (δ : ℝ), System S m δ →
    QuasiInvariant S m → ∀ Y : Set X, MeasurableSet Y → m Y = 0 →
    (∀ s : S, ∀ x, s.val x ∈ Y ↔ x ∈ Y) →
    ∃ H : S → X → ℝ, (∀ s, Measurable (H s)) ∧
      (∀ s x, H s x ∈ Icc 0 (8 / δ)) ∧ (∀ s x, x ∉ Y → H s x = 0) ∧
      ∀ x, Y.indicator (fun _ => (1 : ℝ)) x ≤ divergence S H x

variable [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SigmaCompactSpace X]
  {S : Finset (X ≃ₜ X)} {m : Measure X} {δ : ℝ}

/-- The same bounded continuous field works on an open neighbourhood of K. -/
theorem compact_flow (input : CompactInput X) (h : System S m δ)
    {K : Set X} (hc : IsCompact K) (hn : m K = 0) :
    ∃ (F : S → X → ℝ) (U : Set X), (∀ s, Continuous (F s)) ∧
      (∀ s x, F s x ∈ Icc 0 (4 / δ)) ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, 1 < divergence S F x := by
  obtain ⟨F,b,cf,hb,fb,small,hd⟩ := input S m δ h K hc hn
  refine ⟨F,{x | 1 < divergence S F x},cf,?_,?_,fun _ hx => hd _ hx,fun _ hx => hx⟩
  · intro s x
    have le : b s ≤ ∑ t, b t :=
      Finset.single_le_sum (f := b) (fun i _ => hb i) (Finset.mem_univ s)
    exact ⟨(fb s x).1,(fb s x).2.trans (le.trans small.le)⟩
  · exact isOpen_lt continuous_const
      (continuous_finsetSum _ fun s _ => (cf s).sub ((cf s).comp s.val.symm.continuous))

/-- The resulting Borel field works simultaneously on all of Y. Its divergence
vanishes outside Y by invariance and support. -/
theorem borel_flow (input : BorelInput X) (h : System S m δ)
    (hq : QuasiInvariant S m) {Y : Set X} (hm : MeasurableSet Y) (hn : m Y = 0)
    (hi : ∀ s : S, ∀ x, s.val x ∈ Y ↔ x ∈ Y) :
    ∃ H : S → X → ℝ, (∀ s, Measurable (H s)) ∧
      (∀ s x, H s x ∈ Icc 0 (8 / δ)) ∧ (∀ s x, x ∉ Y → H s x = 0) ∧
      (∀ x ∈ Y, 1 ≤ divergence S H x) ∧ ∀ x ∉ Y, divergence S H x = 0 := by
  obtain ⟨H,me,b,supp,d⟩ := input S m δ h hq Y hm hn hi
  refine ⟨H,me,b,supp,?_,?_⟩
  · intro x hx
    simpa [hx] using d x
  · intro x hx
    apply Finset.sum_eq_zero
    intro s _
    have out : s.val.symm x ∉ Y := by
      intro hin
      apply hx
      simpa using (hi s _).mpr hin
    rw [supp s _ hx, supp s _ out, sub_zero]

end Paper7.Slutsky
