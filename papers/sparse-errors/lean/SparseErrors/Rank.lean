import SparseErrors.Selection
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # §2. Countable Borel independent sets for the site graph -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Priority
variable [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Encode a finite list of distinguishing bits, one for each possible
neighbor. The positions and the bits together encode an independent set. -/
theorem independent (S : Finset G) :
    ∃ u : X → ℕ, Measurable u ∧ ∀ x, ∀ g ∈ S, g • x ≠ x → u (g • x) ≠ u x := by
  obtain ⟨a,ma,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let Z := (↥S → ℕ) × (↥S → Bool)
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat Z
  let ok (p : Z) (x : X) := ∀ g : ↥S, a x (p.1 g) = p.2 g ∧
    (g.val • x ≠ x → a (g.val • x) (p.1 g) ≠ p.2 g)
  have mb (i : ℕ) : Measurable (fun x => a x i) := (measurable_pi_apply i).comp ma
  have test (p) : Measurable (ok p) := Measurable.forall fun g : ↥S =>
    ((mb (p.1 g)).eq measurable_const).and
      (((measurable_const_smul g.val).eq measurable_id).not.imp
      (((mb (p.1 g)).comp (measurable_const_smul g.val)).eq measurable_const).not)
  have ex (x) : ∃ p, ok p x := by
    have hit (g : ↥S) : ∃ i, g.val • x ≠ x → a (g.val • x) i ≠ a x i := by
      by_cases e : g.val • x = x
      · exact ⟨0,fun ne => (ne e).elim⟩
      by_contra! no
      exact e (inj (funext fun i => (no i).2))
    choose k hk using hit
    exact ⟨(k,fun g => a x (k g)),fun g => ⟨rfl,hk g⟩⟩
  obtain ⟨u,m,h⟩ := first (fun p _ => c p) (fun _ => measurable_const) ok test ex
  refine ⟨u,m,?_⟩
  intro x g hg ne e
  obtain ⟨p,hp,ep⟩ := h x
  obtain ⟨q,hq,eq⟩ := h (g • x)
  have : q = p := hc (eq.symm.trans (e.trans ep))
  subst q
  exact (hp ⟨g,hg⟩).2 ne (hq ⟨g,hg⟩).1

end Priority
end SparseErrors
