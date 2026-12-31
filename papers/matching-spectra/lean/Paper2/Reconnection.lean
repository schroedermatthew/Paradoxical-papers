import Paper2.EqualCells
import Paper2.Tagged
import Paper2.LocalGlue

/-!
Lemmas 4 and 8. Both cases admit the same proof by equal cells.
A rational charge can be split into equal nonempty parts even if its
total is zero. In a divisible cone, nonempty cells have nonzero values.
-/
noncomputable section
open Classical TopologicalSpace
namespace Paper2

namespace Filling
variable {J X : Type*} [TopologicalSpace X] {a : J → Set X → ℚ}

def adjust (a : J → Set X → ℚ) (x : X) (w : J → ℚ) (j : J) (U : Set X) : ℚ :=
  a j U - if x ∈ U then w j else 0

theorem charge_adjust (h : ∀ j, ClopenCharge (a j)) (x : X) (w : J → ℚ) (j : J) :
    ClopenCharge (adjust a x w j) := by
  intro U D hu hd
  have he := h j U D hu hd
  by_cases hx : x ∈ U <;> by_cases hy : x ∈ D <;>
    simp [adjust,hx,hy] <;> linarith

theorem Fills.adjust (h : Fills a) (x : X) (w : J → ℚ) :
    Fills (Filling.adjust a x w) := by
  intro U hu hn v
  obtain ⟨C,hc,hcn,hcu,_⟩ := h U hu hn 0
  have : ∃ D : Set X, IsClopen D ∧ D.Nonempty ∧ D ⊆ U ∧ x ∉ D := by
    by_cases hx : x ∈ C
    · exact ⟨U \ C,hu.diff hc,Set.sdiff_nonempty.mpr hcu.2,Set.sdiff_subset,fun he => he.2 hx⟩
    · exact ⟨C,hc,hcn,hcu.1,hx⟩
  obtain ⟨D,hd,hdn,hdu,hx⟩ := this
  obtain ⟨S,hs,hsn,hsd,he⟩ := h D hd hdn v
  refine ⟨S,hs,hsn,⟨hsd.1.trans hdu,fun e => hsd.2 (hdu.trans e)⟩,fun j => ?_⟩
  have hn : x ∉ S := fun ht => hx (hsd.1 ht)
  simp [Filling.adjust,hn,he]

end Filling

namespace Graph.Named
open Preserving.Extension Cells Filling

variable {V I J Q : Type*} [TopologicalSpace V] [CompactSpace V]
  [MetrizableSpace V] [ZeroDimensionalSpace V] [Finite I]
  {G : Presentation V I} {A B : Set V} [Nonempty A] [Nonempty B]

/-- No cyclically reduced named walk remains, including a pair of
parallel edges with distinct names. -/
def Safe (G : Presentation V I) {μ : Set A → Q} {ν : Set B → Q} (f : Preserving μ ν) : Prop :=
  ∀ w, (family μ ν (step (G := G))).Cycle w →
    (family μ ν (step (G := G))).Uses f w → False

/-- **Lemma 8** for clopens in a forest given by finitely many
clopen matchings. The value monoid need not admit cancellation. -/
theorem lemma8 [AddCommMonoid Q] {μ : Set A → Q} {ν : Set B → Q}
    (hg : G.graph.IsAcyclic) (ha : IsClopen A) (hb : IsClopen B) (hd : Disjoint A B)
    (hμ : Pairing.Splitting μ) (hν : Pairing.Splitting ν)
    (div : DivisibleCone Q) (he : μ Set.univ = ν Set.univ) :
    ∃ f : Preserving μ ν, Safe G f := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp ha.1.isCompact
  have ht := tagged hμ.toClopenValue (equalCells_splitting hμ div)
    (homogeneous_splitting hμ) (fun _ => clopenValue_value hμ.toClopenValue)
  have hl : LocalAvoidance μ ν := localAvoidance_of_tagged hμ.toClopenValue ht
  exact splitting hg ha hb hd hμ hν he (hl.canAvoid G ha hb hd)

variable {a : J → Set A → ℚ} {b : J → Set B → ℚ}

/-- **Lemma 4** for simultaneous preservation of all rational coordinates. -/
theorem lemma4 (hg : G.graph.IsAcyclic) (ha : IsClopen A) (hb : IsClopen B)
    (hd : Disjoint A B) (h : ∀ i, ClopenCharge (a i)) (g : ∀ i, ClopenCharge (b i))
    (hf : Fills a) (gf : Fills b) (he : ∀ i, a i Set.univ = b i Set.univ) :
    ∃ f : Preserving (vector a) (vector b), Safe G f := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp ha.1.isCompact
  have hv := vector_value h
  have ht := tagged hv (equalCells_filling h hf) (homogeneous_filling h hf)
    (fun _ => clopenValue_value hv)
  have hl : LocalAvoidance (vector a) (vector b) := localAvoidance_of_tagged hv ht
  exact filling hg ha hb hd h g hf gf he (hl.canAvoid G ha hb hd)

/-- The exceptional homeomorphism in (2). The prescribed discrepancy
on every clopen is exactly the indicated vector mass at x. -/
theorem exceptional (hg : G.graph.IsAcyclic) (ha : IsClopen A) (hb : IsClopen B)
    (hd : Disjoint A B) (h : ∀ i, ClopenCharge (a i)) (g : ∀ i, ClopenCharge (b i))
    (hf : Fills a) (gf : Fills b) (x : A) (w : J → ℚ)
    (he : ∀ i, a i Set.univ - b i Set.univ = w i) :
    ∃ f : Preserving (vector (adjust a x w)) (vector b), Safe G f ∧
      ∀ U, IsClopen U → ∀ i, a i U - b i (f.map '' U) = if x ∈ U then w i else 0 := by
  have hs (i : J) : adjust a x w i Set.univ = b i Set.univ := by
    simp only [adjust,Set.mem_univ,ite_true]
    linarith [he i]
  obtain ⟨f,hf⟩ := lemma4 hg ha hb hd (charge_adjust h x w) g (hf.adjust x w) gf hs
  refine ⟨f,hf,fun U hu i => ?_⟩
  have eq := congrFun (f.preserves U hu) i
  simp only [vector,adjust] at eq
  linarith

end Graph.Named
end Paper2
