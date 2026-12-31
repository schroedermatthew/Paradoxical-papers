import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-! §8.3, Lemma 8. A common small translation puts all convex
combinations with at most d+1 active coefficients off zero. Indeed
each such combination belongs to a proper affine subspace. -/

open Set TopologicalSpace Module

namespace Paper8.Fiber

theorem avoid_spans {I : Type} [Fintype I] {d : ℕ} (v : I → Fin (d+1) → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : Fin (d+1) → ℝ, ‖a‖ < ε ∧ ∀ S : Set I, S.encard ≤ ↑(d+1) →
      a ∉ affineSpan ℝ (v '' S) := by
  classical
  let J := {S : Set I // S.encard ≤ ↑(d+1)}
  let A (j : J) := affineSpan ℝ (v '' j.val)
  let W (j : J) := ((A j : Set (Fin (d+1) → ℝ)))ᶜ
  have op (j : J) : IsOpen (W j) :=
    (A j).isClosed_of_finiteDimensional.isOpen_compl
  have dense (j : J) : Dense (W j) := by
    apply dense_iff_inter_open.mpr
    intro U hu hn
    by_contra bad
    have h : U ⊆ (A j : Set _) := fun x hx => by
      by_contra h
      exact bad ⟨x,hx,h⟩
    have eq : A j = ⊤ := top_unique <| (hu.affineSpan_eq_top hn) ▸
      (affineSpan_le.mpr h)
    exact affineSpan_image_ne_top_of_encard_le_finrank ℝ (V := Fin (d+1) → ℝ)
      (s := j.val) (by simpa only [finrank_pi,Fintype.card_fin] using j.property) v eq
  obtain ⟨a,ha,hd⟩ := (dense_iInter_of_isOpen op dense).exists_dist_lt 0 he
  exact ⟨a,by simpa using hd,fun S hs => mem_iInter.mp ha ⟨S,hs⟩⟩

end Paper8.Fiber
