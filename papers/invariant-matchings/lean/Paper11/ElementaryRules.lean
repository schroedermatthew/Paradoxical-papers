import Paper3.CantorBernstein
import Paper3.Loads

/-!
# Paper 11: loads and the elementary rules (Section 2.1)

The proofs are in the Lean files of Paper 3: loads and matchings, trimming at one end, the complement rule and the Cantor-Bernstein argument. Here are the statements as the text uses them.
-/

namespace Paper11

open Paper3

variable {V I : Type*} [TopologicalSpace V] [Fintype I] (G : ColorGraph V I)

/-- **Loads and matchings, one side.** A clopen matching that covers side `s` on `k` copies exists exactly when there is a locally constant load whose sums are `k` on side `s` and at most
`k` on the other side. -/
theorem clopenSide_iff (s : Bool) (k : ℕ) : k ∈ G.clopenSide s ↔
    ∃ ℓ, G.ValidLoad ℓ ∧ (∀ x, G.side x = s → ∑ i, ℓ x i = k) ∧ (∀ x, G.side x = !s → ∑ i, ℓ x i ≤ k) ∧ IsLocallyConstant ℓ := by
  rw [G.mem_clopenSide_iff_load]
  constructor
  · rintro ⟨ℓ, h, h'⟩
    exact ⟨_, G.trimLoad_valid s k h.toValidLoad, fun x hx => G.trimLoad_source_eq h hx, fun x hx => G.trimLoad_target_le h hx, G.trimLoad_lc s k h'⟩
  · rintro ⟨ℓ, h1, h2, h3, h4⟩
    exact ⟨ℓ, ⟨h1, fun x hx => (h2 x hx).ge, h3⟩, h4⟩

/-- **Loads and matchings, one side**, with Borel instructions. -/
theorem borelSide_iff [MeasurableSpace V] [BorelSpace V] (s : Bool) (k : ℕ) : k ∈ G.borelSide s ↔
    ∃ ℓ, G.ValidLoad ℓ ∧ (∀ x, G.side x = s → ∑ i, ℓ x i = k) ∧ (∀ x, G.side x = !s → ∑ i, ℓ x i ≤ k) ∧ IsBorelMap ℓ := by
  rw [G.mem_borelSide_iff_load]
  constructor
  · rintro ⟨ℓ, h, h'⟩
    exact ⟨_, G.trimLoad_valid s k h.toValidLoad, fun x hx => G.trimLoad_source_eq h hx, fun x hx => G.trimLoad_target_le h hx, G.trimLoad_borel s k h'⟩
  · rintro ⟨ℓ, h1, h2, h3, h4⟩
    exact ⟨ℓ, ⟨h1, fun x hx => (h2 x hx).ge, h3⟩, h4⟩

/-- **Loads and perfect matchings.** All sums of the load are `k`. -/
theorem perfect_iff [MeasurableSpace V] [BorelSpace V] (k : ℕ) :
    (k ∈ G.clopenPerfect ↔ ∃ ℓ, G.ValidLoad ℓ ∧ (∀ x, ∑ i, ℓ x i = k) ∧ IsLocallyConstant ℓ) ∧
      (k ∈ G.borelPerfect ↔ ∃ ℓ, G.ValidLoad ℓ ∧ (∀ x, ∑ i, ℓ x i = k) ∧ IsBorelMap ℓ) := by
  rw [G.mem_clopenPerfect_iff_load, G.mem_borelPerfect_iff_load]
  exact ⟨⟨fun ⟨ℓ, h, h'⟩ => ⟨ℓ, h.toValidLoad, h.total, h'⟩, fun ⟨ℓ, h1, h2, h3⟩ => ⟨ℓ, ⟨h1, h2⟩, h3⟩⟩,
    ⟨fun ⟨ℓ, h, h'⟩ => ⟨ℓ, h.toValidLoad, h.total, h'⟩, fun ⟨ℓ, h1, h2, h3⟩ => ⟨ℓ, ⟨h1, h2⟩, h3⟩⟩⟩

/-- **Addition.** Each of the six spectra contains zero and is closed under addition. -/
theorem addition [MeasurableSpace V] [BorelSpace V] :
    (0 ∈ G.clopenPerfect ∧ ∀ j k, j ∈ G.clopenPerfect → k ∈ G.clopenPerfect → j + k ∈ G.clopenPerfect) ∧
    (∀ s, 0 ∈ G.clopenSide s ∧ ∀ j k, j ∈ G.clopenSide s → k ∈ G.clopenSide s → j + k ∈ G.clopenSide s) ∧
    (0 ∈ G.borelPerfect ∧ ∀ j k, j ∈ G.borelPerfect → k ∈ G.borelPerfect → j + k ∈ G.borelPerfect) ∧
    ∀ s, 0 ∈ G.borelSide s ∧ ∀ j k, j ∈ G.borelSide s → k ∈ G.borelSide s → j + k ∈ G.borelSide s :=
  ⟨⟨G.clopenPerfectMonoid.zero_mem, fun _ _ => G.clopenPerfectMonoid.add_mem⟩, fun s => ⟨(G.clopenSideMonoid s).zero_mem, fun _ _ => (G.clopenSideMonoid s).add_mem⟩,
    ⟨G.borelPerfectMonoid.zero_mem, fun _ _ => G.borelPerfectMonoid.add_mem⟩, fun s => ⟨(G.borelSideMonoid s).zero_mem, fun _ _ => (G.borelSideMonoid s).add_mem⟩⟩

/-- **Unit loads and the complement rule.** In a `d`-regular graph `d` is a clopen perfect count, and a cover of side `s` on `k` copies gives a cover of the other side on `(d - 1) k`
copies. -/
theorem complement_rule [MeasurableSpace V] [BorelSpace V] {d : ℕ} (hreg : G.Regular d) : d ∈ G.clopenPerfect ∧
    (∀ s, ∀ k ∈ G.clopenSide s, (d - 1) * k ∈ G.clopenSide (!s)) ∧ ∀ s, ∀ k ∈ G.borelSide s, (d - 1) * k ∈ G.borelSide (!s) :=
  ⟨G.degree_mem_clopenPerfect hreg, fun _ _ hk => G.clopenSide_complement hreg hk, fun _ _ hk => G.borelSide_complement hreg hk⟩

/-- **Two injections give a perfect matching**: `B = B₀ ∩ B₁`. -/
theorem borelPerfect_inter [MeasurableSpace V] [BorelSpace V] : G.borelPerfect = G.borelSide false ∩ G.borelSide true := G.borelPerfect_eq_inter

end Paper11
