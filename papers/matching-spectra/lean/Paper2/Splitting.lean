import Paper2.BackAndForth
import Paper2.Filling

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Pairing
open Avoidance
variable {X Y Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommMonoid Q] {μ : Set X → Q} {ν : Set Y → Q}

theorem partition (h : ClopenValue μ) {U D : Set X} (hu : IsClopen U) (hd : IsClopen D) :
    μ (U ∩ D) + μ (U \ D) = μ U := by
  rw [← h.union _ _ (hu.inter hd) (hu.diff hd)
    (Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)), Set.inter_union_sdiff]

/-- The binary splitting property for the positive cone in §10.1. -/
structure Splitting (μ : Set X → Q) : Prop extends ClopenValue μ where
  detects : ∀ U, IsClopen U → U.Nonempty → μ U ≠ 0
  split_value : ∀ U, IsClopen U → ∀ a b, a+b = μ U →
    ∃ D, IsClopen D ∧ μ (U ∩ D) = a ∧ μ (U \ D) = b

theorem Splitting.nonempty_iff (h : Splitting μ) {U : Set X} (hu : IsClopen U) :
    U.Nonempty ↔ μ U ≠ 0 :=
  ⟨h.detects _ hu,fun hne => by
    by_contra he
    exact hne (by rw [Set.not_nonempty_iff_eq_empty.mp he,h.empty])⟩

theorem Splitting.canSplit (h : Splitting μ) (g : Splitting ν) : CanSplit μ ν := by
  intro A B U ha hb hu he
  obtain ⟨D,hd,h1,h2⟩ := g.split_value B hb _ _ ((partition h.toClopenValue ha hu).trans he.1)
  exact ⟨D,hd,⟨h1.symm,by rw [h.nonempty_iff (ha.inter hu),g.nonempty_iff (hb.inter hd),h1]⟩,
    ⟨h2.symm,by rw [h.nonempty_iff (ha.diff hu),g.nonempty_iff (hb.diff hd),h2]⟩⟩

variable [Nonempty X] [Nonempty Y] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
  [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

theorem splitting_homeomorph (h : Splitting μ) (g : Splitting ν) (he : μ Set.univ = ν Set.univ) :
    ∃ f : X ≃ₜ Y, ∀ U, IsClopen U → μ U = ν (f '' U) :=
  back_and_forth h.toClopenValue g.toClopenValue he (h.canSplit g) (g.canSplit h)

end Paper2.Pairing

namespace Paper2.Filling
open Avoidance Pairing
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {μ : J → Set X → ℚ} {ν : J → Set Y → ℚ}

def vector (μ : J → Set X → ℚ) (A : Set X) (i : J) := μ i A

theorem vector_value (h : ∀ i, ClopenCharge (μ i)) : ClopenValue (vector μ) := by
  constructor
  · ext i
    simpa [vector] using h i ∅ ∅ isClopen_empty isClopen_empty
  · intro U A hu ha hd
    ext i
    have e := h i _ _ (hu.union ha) hu
    rw [Set.union_inter_cancel_left,Set.union_sdiff_left,hd.symm.sdiff_eq_left] at e
    exact e.symm

theorem Fills.canSplit (hf : Fills ν) (h : ∀ i, ClopenCharge (μ i))
    (g : ∀ i, ClopenCharge (ν i)) : CanSplit (vector μ) (vector ν) := by
  intro A B U ha hb hu he
  by_cases h1 : (A ∩ U).Nonempty
  · by_cases h2 : (A \ U).Nonempty
    · obtain ⟨W,hw,hw',hs,hwv⟩ := hf B hb (he.2.mp (h1.mono Set.inter_subset_left))
        (vector μ (A ∩ U))
      have hd := Set.sdiff_nonempty.mpr hs.2
      have hv : vector μ (A ∩ U) = vector ν (B ∩ W) := by
        rw [Set.inter_eq_self_of_subset_right hs.1]
        exact (funext hwv).symm
      refine ⟨W,hw,⟨hv,⟨fun _ => hw'.mono (fun _ a => ⟨hs.1 a,a⟩),fun _ => h1⟩⟩,
        ⟨?_,⟨fun _ => hd,fun _ => h2⟩⟩⟩
      apply add_left_cancel (a := vector μ (A ∩ U))
      rw [partition (vector_value h) ha hu,hv,partition (vector_value g) hb hw,he.1]
    · have hs : A ⊆ U := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h2)
      refine ⟨Set.univ,isClopen_univ,?_⟩
      rw [Set.inter_eq_self_of_subset_left hs,Set.inter_univ,Set.sdiff_univ,
        Set.not_nonempty_iff_eq_empty.mp h2]
      exact ⟨he,⟨(vector_value h).empty.trans (vector_value g).empty.symm,by simp⟩⟩
  · have hd := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h1)
    refine ⟨∅,isClopen_empty,?_⟩
    rw [hd.sdiff_eq_left,Set.sdiff_empty,Set.inter_empty,Set.not_nonempty_iff_eq_empty.mp h1]
    exact ⟨⟨(vector_value h).empty.trans (vector_value g).empty.symm,by simp⟩,he⟩

variable [Nonempty X] [Nonempty Y] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
  [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

/-- §4, consequence 2 for filling rational vector charges. -/
theorem filling_homeomorph (h : ∀ i, ClopenCharge (μ i)) (g : ∀ i, ClopenCharge (ν i))
    (hf : Fills μ) (gf : Fills ν) (he : ∀ i, μ i Set.univ = ν i Set.univ) :
    ∃ f : X ≃ₜ Y, ∀ U, IsClopen U → ∀ i, μ i U = ν i (f '' U) := by
  obtain ⟨f,hf⟩ := back_and_forth (vector_value h) (vector_value g) (funext he)
    (gf.canSplit h g) (hf.canSplit g h)
  exact ⟨f,fun U hU => congrFun (hf U hU)⟩

end Paper2.Filling
