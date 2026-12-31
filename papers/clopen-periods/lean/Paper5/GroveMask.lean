import Paper5.GroveLeading
import Paper5.GroveLinks

/-!
# A clopen equivariant cutoff

For a nonempty tuple T only finitely many translates belong to the
finite support of the formal coefficients. Retain T precisely when
the coefficient vanishes at all these translates. The empty tuple
can be discarded throughout the positive-degree step.
-/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset TopologicalSpace
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L
local notation "E" => Edge Γ L
local notation "Z" => F.Stopped

variable {F} {T : Finset (Edge Γ L)} {x : X}

theorem Apart.carry (h : F.Apart T x) (g : Γ) : F.Apart (move g T) (g • x) := by
  constructor
  · intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact (F.eqv g _ _ _).mpr (h.1 u hu)
  intro e he f hf ne b
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  have t : F.Linked (g • x) (g • u.1) (g • v.1) := b
  apply h.2 u hu v hv (fun a => ne (a ▸ rfl))
  simpa only [inv_smul_smul] using t.carry g⁻¹

variable (D : Finset (Finset (Edge Γ L))) (A : Finset (Edge Γ L) → C(X,ℤ))
  (hs : ∀ T ∉ D, A T = 0)

def keep (A : Finset (Edge Γ L) → C(X,ℤ)) (T : Finset (Edge Γ L)) : Set X :=
  {x | T.Nonempty ∧ ∀ g : Γ, A (move g T) (g • x) = 0}

theorem keep_move (g : Γ) (T : Finset (Edge Γ L)) (x : X) :
    g • x ∈ keep A (move g T) ↔ x ∈ keep A T := by
  simp only [keep,Set.mem_ofPred_eq]
  have e : (move g T).Nonempty ↔ T.Nonempty := image_nonempty
  rw [e]
  refine and_congr_right fun _ => ⟨fun h p => ?_,fun h p => ?_⟩
  · have he := h (p*g⁻¹)
    rwa [move_mul,inv_mul_cancel_right,mul_smul,inv_smul_smul] at he
  rw [move_mul,← mul_smul]
  exact h _

include hs in
theorem keep_clopen [ContinuousConstSMul Γ X] (T : Finset (Edge Γ L)) : IsClopen (keep A T) := by
  by_cases h : T.Nonempty
  · obtain ⟨e,he⟩ := h
    let P : Finset Γ := (D.biUnion id).image (fun u : E => u.1.pos * e.1.pos⁻¹)
    have fin (g : Γ) (t : move g T ∈ D) : g ∈ P := by
      refine mem_image.mpr ⟨g • e,mem_biUnion.mpr ⟨_,t,mem_image_of_mem _ he⟩,?_⟩
      exact mul_inv_cancel_right g e.1.pos
    have eq : keep A T = ⋂ g : P, {x | A (move g.val T) (g.val • x) = 0} := by
      ext x
      refine ⟨fun a => Set.mem_iInter.mpr fun g => a.2 _,fun b => ⟨⟨_,he⟩,fun g => ?_⟩⟩
      by_cases hg : move g T ∈ D
      · exact Set.mem_iInter.mp b ⟨g,fin g hg⟩
      rw [hs _ hg,zero_apply]
    rw [eq]
    exact isClopen_iInter_of_finite fun g =>
      (isClopen_discrete ({0} : Set ℤ)).preimage
        ((A _).continuous.comp (continuous_const_smul g.val))
  rw [show keep A T = ∅ by ext; simp [keep,h]]
  exact isClopen_empty

end Paper5.Grove.Family
