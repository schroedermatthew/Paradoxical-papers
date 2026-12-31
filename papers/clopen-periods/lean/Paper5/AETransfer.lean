import Paper5.AELocal
import Paper5.AEOrbit
import Paper5.AEPieces

/-! # From a clopen set to the whole space (§3.3)

The two local substitutions preserve all the multiplicities simultaneously.
The positive increase in the number of copies rules out finite orbit sections.
-/

noncomputable section
open TopologicalSpace
namespace Paper5.AE

variable {G Z : Type} [Group G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z] {A : Set Z} [CompactSpace Z] [T2Space Z]
  [ZeroDimensionalSpace Z] {q k : ℕ}

/-- Subdivide an ambient rearrangement into translations belonging to the
full group, or a full-group rearrangement into ambient translations. -/
theorem transfer (hA : IsClopen A) (hk : 0 < k)
    (step : Moves G (stack A q) (stack A (q+k))) (i j : ℕ) :
    Equidecomp (fullGroup G A) A i j ↔ Moves G (stack A i) (stack A j) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
  rw [inner_iff,ambient_iff hA]
  constructor
  · intro h
    apply h.change (fun f => Subtype.val_injective.comp (motion f).injective)
    intro f x _
    obtain ⟨g,U,hU,hx,e⟩ := local_translate f x
    exact ⟨g,U,hU,hx,fun y hy => (e y hy).symm⟩
  · intro h
    apply h.change (fun g => (motion g).injective.comp Subtype.val_injective)
    exact fun g x hx => local_extension hA (moving hk step) x g hx

end Paper5.AE
