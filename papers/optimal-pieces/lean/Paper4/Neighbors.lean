import Paper4.Peeling

/-!
# Paper 4: the expansion condition (7) in terms of sets of neighbors (Section 4.1)

The structure `Expands` speaks about all finite sets that contain the neighbors of a finite set. Here we show that this is the
condition `|N(F)| ≥ a |F|` of the text for finite sets of sources and for finite sets of targets.
-/

namespace Paper4

open scoped Classical

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] [Fintype ι] {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ}

/-- The set `N(E)` of all targets that are joined to a source in `E`. For a set `F` of targets the set `N(F)` is
`nbhd S row s F`. -/
noncomputable def nbhdOf (T : J → Set Z) (row : ι → J) (s : ι → Γ) (E : Finset Z) : Finset (J × Z) :=
  ((E ×ˢ (Finset.univ : Finset ι)).filter fun p => s p.2 • p.1 ∈ T (row p.2)).image fun p => (row p.2, s p.2 • p.1)

theorem mem_nbhdOf {E : Finset Z} {q : J × Z} :
    q ∈ nbhdOf T row s E ↔ ∃ x ∈ E, ∃ i, s i • x ∈ T (row i) ∧ (row i, s i • x) = q := by
  simp only [nbhdOf, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨x, i, ⟨hx, h⟩, e⟩
    exact ⟨x, hx, i, h, e⟩
  · rintro ⟨x, hx, i, h, e⟩
    exact ⟨x, i, ⟨hx, h⟩, e⟩

/-- **The condition (7)** with the factor `a`. -/
theorem expands_iff {a : ℝ} : Expands S T row s a ↔
    (∀ E : Finset Z, (∀ x ∈ E, x ∈ S) → a * (E.card : ℝ) ≤ (nbhdOf T row s E).card) ∧
      ∀ F : Finset (J × Z), (∀ q ∈ F, q.2 ∈ T q.1) → a * (F.card : ℝ) ≤ (nbhd S row s F).card := by
  constructor
  · intro h
    exact ⟨fun E hE => h.source E _ hE fun x hx i hi => mem_nbhdOf.2 ⟨x, hx, i, hi, rfl⟩, fun F hF =>
      h.target F _ hF fun q hq i hi hx => mem_nbhd.2 ⟨q, hq, mem_srcs.2 ⟨i, hi, hx, rfl⟩⟩⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro E Y hE hY
      refine (h1 E hE).trans ?_
      have h3 : nbhdOf T row s E ⊆ Y := fun q hq => by
        obtain ⟨x, hx, i, hi, rfl⟩ := mem_nbhdOf.1 hq
        exact hY x hx i hi
      exact_mod_cast Finset.card_le_card h3
    · intro F X hF hX
      refine (h2 F hF).trans ?_
      have h3 : nbhd S row s F ⊆ X := fun x hx => by
        obtain ⟨q, hq, h4⟩ := mem_nbhd.1 hx
        obtain ⟨i, hi, hxS, rfl⟩ := mem_srcs.1 h4
        exact hX q hq i hi hxS
      exact_mod_cast Finset.card_le_card h3

end Paper4
