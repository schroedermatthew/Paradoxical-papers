import Paper2.BuildBlocks
import Paper2.BlockFinish
import Paper2.Interchange

/-!
# Theorem 6 from the ambient embedding of §10.1

This module turns a cone embedding into a colored forest. BoxEmbedding
constructs the required embedding and discharges this premise.
-/
namespace Paper2

variable {d t : ℕ} [NeZero d]

/-- §10.1. The box embeds in a countable simple divisible refinement cone. -/
def ConeEmbedding (t d : ℕ) [NeZero d] : Prop :=
  ∃ (Q : Type) (_ : AddCommMonoid Q), Countable Q ∧ SimpleCone Q ∧ DivisibleCone Q ∧ Refines Q ∧
    (∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0) ∧
    ∃ ι : BoxCone t d →+ Q, Function.Injective ι

theorem ConeEmbedding.blocks (h : ConeEmbedding t d)
    (ht : 2 ≤ t) (hd : max (t+2) (2*t-1) ≤ d) (b : Bool)
    (hb : b = true → t = 2 ∧ 5 ≤ d) :
    ∃ F : Forest d (d-t + d*t*(t+1)), ∃ H : F.BlockConstruction t,
      b = true → F.G.Route (Graph.stack F.G.left 1) (Graph.stack H.Z 1) := by
  obtain ⟨Q,inst,ct,hs,hdiv,hr,hc,ι,hi⟩ := h
  obtain ⟨S⟩ := three_sheets ht hs hdiv hr hc ι hi
  obtain ⟨G,reg,acy,⟨B⟩,hl,hv,hy,ret,hz⟩ := S.build ht hd b hb
  have count : Fintype.card (BlockPalette d t) = d-t + d*t*(t+1) := by
    simp [BlockPalette,Entry,← mul_assoc]
    omega
  rw [← count]
  exact S.package G reg acy B hl hv hy ret b hz

/-- The threshold example, with its explicit color bound. -/
theorem theorem6_of_embedding (ht : 2 ≤ t) (hd : max (t+2) (2*t-1) ≤ d) (h : ConeEmbedding t d) :
    ∃ F : Forest d (d-t + d*t*(t+1)), F.Threshold t := by
  obtain ⟨F,H,_⟩ := h.blocks ht hd false (by simp)
  exact ⟨F,H.threshold ht (by omega)⟩

/-- The asymmetric version in either orientation. -/
theorem theorem6_asymmetric_of_embedding (hd : 5 ≤ d) (h : ConeEmbedding 2 d) (left : Bool) :
    ∃ F : Forest d (d-2 + d*2*(2+1)), F.Threshold 2 ∧
      (F.G.ProperlyInfinite F.G.left ↔ left = true) ∧
      (F.G.ProperlyInfinite F.G.leftᶜ ↔ left = false) := by
  obtain ⟨_,H,hz⟩ := h.blocks le_rfl (by omega) true (fun _ => ⟨rfl,hd⟩)
  exact H.prescribedSide hd (hz rfl) left

end Paper2
