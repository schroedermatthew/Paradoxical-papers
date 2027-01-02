/- Changed on 1 January 2027, with a weaker hypothesis. The README of this folder lists the changes. -/
import Weiss.Local.Invariant

/-! # Borel local lemma for amenable actions

Section 4 of *Borel hyperfiniteness of amenable group actions*.
The tests use finite move lists and can have stabilizers. All chart
weights are equal, so we work with integer powers of probabilities.
-/

set_option autoImplicit false
noncomputable section

open scoped Classical Pointwise
open Finset
namespace Weiss

/-- Avoid all local forbidden events. The probability hypothesis uses an
arbitrary finite coloring separating the distinct sites in the test.
Repeated moves reaching one site use the same random coordinate. -/
theorem borel_local_lemma
    {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X]
    {Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : FOne.Centers G X)
    (T : Finset G) (hs : FOne.SymmMoves T)
    (bad : X → (G → Ω) → Prop)
    (hb : ∀ u : G → Ω, MeasurableSet {x | bad x u})
    (hloc : ∀ (x : X) (u v : G → Ω), (∀ g ∈ T, u g = v g) → (bad x u ↔ bad x v))
    (p0 : ℝ) (hp0 : 0 ≤ p0) (htiny : 4 * ((T * T).card : ℝ) * p0 < 1)
    (hprob : ∀ (x : X) (d : ℕ) (χ : X → Fin d), 0 < d →
      (∀ g ∈ T, ∀ h ∈ T, χ (g • x) = χ (h • x) → g • x = h • x) →
      (∑ σ : Fin d → Ω, FOne.ind (bad x (fun g => σ (χ (g • x))))) ≤
        p0 ^ 2 * (Fintype.card (Fin d → Ω) : ℝ)) :
    ∃ f : X → Ω, Measurable f ∧ ∀ x, ¬ bad x (fun g => f (g • x)) := by
  -- Work with the discrete alphabet internally, then forget the extra measurable sets.
  let : MeasurableSpace Ω := ⊤
  obtain ⟨n, d, ⟨C⟩⟩ := Local.charts_exist hm ha hs
  have h : Local.Tests T bad := ⟨hm, hb, hloc⟩
  have hsmall (x : X) :
      (∑ σ : Fin d → Ω, FOne.ind (bad x (fun g => σ (C.c (g • x))))) ≤
        p0 ^ 2 * (Fintype.card (Fin d → Ω) : ℝ) := by
    refine hprob x d C.c (C.c x).pos ?_
    intro g hg g' hg'
    exact C.sep_sites (Local.mem_sites.mpr ⟨g, hg, rfl⟩)
      (Local.mem_sites.mpr ⟨g', hg', rfl⟩)
  obtain ⟨f, hf, hgood⟩ := C.run h (C.start hp0 htiny hsmall)
  exact ⟨f, hf.mono le_rfl le_top, hgood⟩

end Weiss
