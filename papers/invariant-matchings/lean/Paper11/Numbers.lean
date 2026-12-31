import Paper3.RealIndependence
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Paper 11: the countable field and the independent numbers (proof of Lemma 3)

The proof of Lemma 3 uses real numbers `α₁`, `α₂` and `t τ n ∈ (0, 1/n)` such that `1`, `α₁`, `α₂` and all `t τ n` are linearly independent over the
rationals, and the field `K` that they generate. The index `n` starts at `0` here, so `t τ n < 1/(n+1)`.

On the field there are rational linear maps with prescribed values on these numbers. They give the charges of intervals.
-/

namespace Paper11

open Set Paper3.MinimalCenter

/-- The numbers and the field in the proof of Lemma 3. -/
structure Numbers (𝓕 : Type*) where
  K : Subfield ℝ
  countable : Countable K
  α₁ : K
  α₂ : K
  t : 𝓕 → ℕ → K
  t_pos : ∀ τ n, 0 < t τ n
  t_lt : ∀ τ n, t τ n < 1 / (n + 1)
  indep : ∀ k₁ k₂ n : ℤ, (k₁ : ℝ) * α₁ + k₂ * α₂ = n → k₁ = 0 ∧ k₂ = 0
  exists_map : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (c : V) (w : 𝓕 → ℕ → V), ∃ π : K →ₗ[ℚ] V, π 1 = c ∧ ∀ τ n, π (t τ n) = w τ n

/-- A linear map with prescribed values on linearly independent vectors. -/
theorem exists_linearMap {ι k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {v : ι → V}
    (hv : LinearIndependent k v) (w : ι → W) : ∃ f : V →ₗ[k] W, ∀ i, f (v i) = w i := by
  obtain ⟨g, hg⟩ := ((Module.Basis.span hv).constr k w).exists_extend
  refine ⟨g, fun i => ?_⟩
  have h1 := LinearMap.congr_fun hg (Module.Basis.span hv i)
  rw [LinearMap.comp_apply, Module.Basis.constr_basis] at h1
  rw [← h1, Module.Basis.span_apply]
  rfl

theorem exists_numbers (𝓕 : Type*) [Countable 𝓕] : Nonempty (Numbers 𝓕) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (𝓕 × ℕ)
  -- the independent sequence of Paper 3, with `1` at the index zero
  let c : Fin 3 ⊕ 𝓕 × ℕ → ℕ := Sum.elim (fun i => i.1) fun p => e p + 3
  have hc : Function.Injective c := by
    rintro (i | p) (j | q) h
    · exact congrArg Sum.inl (Fin.ext h)
    · have h1 : i.1 = e q + 3 := h
      omega
    · have h1 : e p + 3 = j.1 := h
      omega
    · have h1 : e p + 3 = e q + 3 := h
      exact congrArg Sum.inr (he (by omega))
  let v : Fin 3 ⊕ 𝓕 × ℕ → ℝ := fun i => qIndepSeq (c i)
  have hv : LinearIndependent ℚ v := linearIndependent_qIndepSeq.comp c hc
  -- rational multiples that lie in the prescribed intervals
  have hr : ∀ p : 𝓕 × ℕ, ∃ r : ℚ, r ≠ 0 ∧ 0 < (r : ℝ) * v (Sum.inr p) ∧ (r : ℝ) * v (Sum.inr p) < 1 / (p.2 + 1) := fun p => by
    have h1 : v (Sum.inr p) ≠ 0 := hv.ne_zero (Sum.inr p)
    have h2 : (0 : ℝ) < 1 / (p.2 + 1) := by positivity
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · obtain ⟨r, h4, h5⟩ := exists_rat_btwn (div_neg_of_pos_of_neg h2 h3)
      have h6 : (r : ℝ) * v (Sum.inr p) < 1 / (p.2 + 1) := (div_lt_iff_of_neg h3).1 h4
      refine ⟨r, fun h => ?_, mul_pos_of_neg_of_neg h5 h3, h6⟩
      rw [h, Rat.cast_zero] at h5
      exact lt_irrefl _ h5
    · obtain ⟨r, h4, h5⟩ := exists_rat_btwn (div_pos h2 h3)
      have h6 : (r : ℝ) * v (Sum.inr p) < 1 / (p.2 + 1) := (lt_div_iff₀ h3).1 h5
      refine ⟨r, fun h => ?_, mul_pos h4 h3, h6⟩
      rw [h, Rat.cast_zero] at h4
      exact lt_irrefl _ h4
  choose r hr0 hr1 hr2 using hr
  let u : Fin 3 ⊕ 𝓕 × ℕ → ℚˣ := Sum.elim (fun _ => 1) fun p => Units.mk0 (r p) (hr0 p)
  let gen : Fin 3 ⊕ 𝓕 × ℕ → ℝ := fun i => u i • v i
  have hgen : LinearIndependent ℚ gen := hv.units_smul u
  have hgen0 : gen (Sum.inl 0) = 1 := by
    change (1 : ℚˣ) • qIndepSeq 0 = 1
    rw [one_smul, qIndepSeq_zero]
  have hgent : ∀ p, gen (Sum.inr p) = (r p : ℝ) * v (Sum.inr p) := fun p => by
    change (Units.mk0 (r p) (hr0 p)) • v (Sum.inr p) = _
    rw [Units.smul_mk0, Rat.smul_def]
  let K : Subfield ℝ := Subfield.closure (range gen)
  have hK : ∀ i, gen i ∈ K := fun i => Subfield.subset_closure (mem_range_self i)
  have hcount : Countable K := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (Subfield.cardinalMk_closure_le_max (range gen)).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.2 (countable_range gen).to_subtype
  let g : Fin 3 ⊕ 𝓕 × ℕ → K := fun i => ⟨gen i, hK i⟩
  let ι : K →ₗ[ℚ] ℝ := ⟨⟨fun x => x.1, fun _ _ => rfl⟩, fun q x => by
    change ((q • x : K) : ℝ) = q • (x : ℝ)
    rfl⟩
  have hg : LinearIndependent ℚ g := LinearIndependent.of_comp ι hgen
  refine ⟨⟨K, hcount, g (Sum.inl 1), g (Sum.inl 2), fun τ n => g (Sum.inr (τ, n)), fun τ n => ?_, fun τ n => ?_, fun k₁ k₂ n h => ?_, ?_⟩⟩
  · change (0 : ℝ) < gen (Sum.inr (τ, n))
    rw [hgent]; exact hr1 (τ, n)
  · have h1 : gen (Sum.inr (τ, n)) < 1 / ((n : ℝ) + 1) := by rw [hgent]; exact hr2 (τ, n)
    have h2 : ((1 / ((n : K) + 1) : K) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    change gen (Sum.inr (τ, n)) < ((1 / ((n : K) + 1) : K) : ℝ)
    rw [h2]; exact h1
  · have h1 : ∑ i : Fin 3, (![-(n : ℚ), k₁, k₂] i) • gen (Sum.inl i) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hgen0,
        Rat.smul_def]
      have h2 : (k₁ : ℝ) * gen (Sum.inl 1) + k₂ * gen (Sum.inl 2) = n := h
      push_cast
      linarith
    have h2 := Fintype.linearIndependent_iff.1 (hgen.comp Sum.inl Sum.inl_injective) _ h1
    have h3 := h2 1
    have h4 := h2 2
    simp only [Matrix.cons_val_one, Matrix.cons_val, Int.cast_eq_zero] at h3 h4
    exact ⟨h3, h4⟩
  · intro V _ _ c w
    obtain ⟨π, hπ⟩ := exists_linearMap hg (Sum.elim (fun _ => c) fun p => w p.1 p.2)
    refine ⟨π, ?_, fun τ n => hπ (Sum.inr (τ, n))⟩
    have h1 : g (Sum.inl 0) = 1 := Subtype.ext hgen0
    rw [← h1]; exact hπ (Sum.inl 0)

end Paper11
