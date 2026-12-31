import Paper2.Union
import Paper2.Interchange
import Paper2.Filling

/-!
# §7.1. Two old forests and the unused vertex space

The first old copy reverses the sides. All three summands contribute to the
same rational charge in each coordinate, while any single summand can
supply all coordinates simultaneously inside a clopen meeting it.
-/

namespace Paper2.Graph

open Filling

variable {X Y I K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (G : Graph X I) {U : Set Y}

/-- The extra space has its own side assignment and no old edges. -/
def isolated (hU : IsClopen U) : Graph Y I where
  left := U
  left_clopen := hU
  active := fun _ => ∅
  clopen := fun _ => isClopen_empty
  turn := fun _ => Homeomorph.refl _
  invol := fun _ _ => rfl
  stays := fun _ _ h => h
  changes := fun _ _ h => False.elim h
  unique := fun _ _ _ h => False.elim h

def twins (hU : IsClopen U) : Graph (X ⊕ X ⊕ Y) I :=
  G.swapSides.disjointSum (G.disjointSum (isolated hU))

theorem twins_acyclic (hU : IsClopen U) (hg : G.graph.IsAcyclic) :
    (G.twins hU).graph.IsAcyclic := by
  refine disjointSum_acyclic _ _ hg (disjointSum_acyclic _ _ hg ?_)
  have e : (isolated (I := I) hU).graph = ⊥ := by
    ext x y
    exact iff_of_false (fun ⟨_, hx, _⟩ => hx) (fun h => h)
  rw [e]
  exact SimpleGraph.isAcyclic_bot

theorem disjointSum_pair_inr (H : Graph Y I) (r : Set (X ⊕ Y) × Set (X ⊕ Y))
    (hr : r ∈ (G.disjointSum H).pairs) :
    (Sum.inr ⁻¹' r.1, Sum.inr ⁻¹' r.2) ∈ H.pairs := by
  obtain ⟨i, hc, hs, he⟩ := hr
  refine ⟨i, hc.preimage continuous_inr, fun y hy => hs hy, ?_⟩
  change Sum.inr ⁻¹' r.2 = H.turn i '' (Sum.inr ⁻¹' r.1)
  rw [he]
  ext x
  constructor
  · rintro ⟨y | y, hy, h⟩
    · exact (Sum.inl_ne_inr h).elim
    · exact ⟨y, hy, Sum.inr.inj h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Sum.inr y, hy, rfl⟩

/-- Addition over a disjoint sum, coordinate by coordinate. -/
def sumCharge (a : K → Set X → ℚ) (b : K → Set Y → ℚ) (k : K) (D : Set (X ⊕ Y)) : ℚ :=
  a k (Sum.inl ⁻¹' D) + b k (Sum.inr ⁻¹' D)

section Sum
variable {a : K → Set X → ℚ} {b : K → Set Y → ℚ}

theorem sumCharge_clopen (ha : ∀ k, ClopenCharge (a k)) (hb : ∀ k, ClopenCharge (b k))
    (k : K) : ClopenCharge (sumCharge a b k) := by
  intro D E hD hE
  have h := ha k _ _ (hD.preimage continuous_inl) (hE.preimage continuous_inl)
  have g := hb k _ _ (hD.preimage continuous_inr) (hE.preimage continuous_inr)
  simp only [sumCharge, Set.preimage_inter, Set.preimage_sdiff]
  linarith

theorem sumCharge_invariant (H : Graph Y I)
    (ha : ∀ k, Invariant G.pairs (a k)) (hb : ∀ k, Invariant H.pairs (b k)) (k : K) :
    Invariant (G.disjointSum H).pairs (sumCharge a b k) :=
  ⟨sumCharge_clopen (fun j => (ha j).1) (fun j => (hb j).1) k, fun r hr =>
    congrArg₂ (· + ·) ((ha k).2 _ (G.disjointSum_pair_inl H r hr))
      ((hb k).2 _ (G.disjointSum_pair_inr H r hr))⟩

private theorem charge_zero {a : Set X → ℚ} (h : ClopenCharge a) : a ∅ = 0 := by
  simpa using h ∅ ∅ isClopen_empty isClopen_empty

omit [TopologicalSpace X] in
theorem sumCharge_inl (a : K → Set X → ℚ) (hb : ∀ k, ClopenCharge (b k))
    (k : K) (A : Set X) : sumCharge a b k (Sum.inl '' A) = a k A := by
  have e : Sum.inr ⁻¹' ((Sum.inl : X → X ⊕ Y) '' A) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => Sum.inl_ne_inr h
  rw [sumCharge, Set.preimage_image_eq _ Sum.inl_injective, e, charge_zero (hb k), add_zero]

omit [TopologicalSpace Y] in
theorem sumCharge_inr (ha : ∀ k, ClopenCharge (a k)) (b : K → Set Y → ℚ)
    (k : K) (B : Set Y) : sumCharge a b k (Sum.inr '' B) = b k B := by
  have e : Sum.inl ⁻¹' ((Sum.inr : Y → X ⊕ Y) '' B) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => Sum.inr_ne_inl h
  rw [sumCharge, Set.preimage_image_eq _ Sum.inr_injective, e, charge_zero (ha k), zero_add]

theorem sumCharge_fills (ha : ∀ k, ClopenCharge (a k)) (hb : ∀ k, ClopenCharge (b k))
    (fa : Fills a) (fb : Fills b) : Fills (sumCharge a b) := by
  rintro D hD ⟨x | y, h⟩ w
  · obtain ⟨A, hA, ⟨z, hz⟩, hs, hw⟩ :=
      fa _ (hD.preimage continuous_inl) ⟨x, h⟩ w
    refine ⟨sumSet A ∅, sumSet_clopen hA isClopen_empty, ⟨Sum.inl z, hz⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro (u | v) hu
      · exact hs.1 hu
      · exact False.elim hu
    · exact fun hd => hs.2 (fun _ hu => hd hu)
    · intro k
      change a k A + b k ∅ = w k
      rw [hw, charge_zero (hb k), add_zero]
  · obtain ⟨B, hB, ⟨z, hz⟩, hs, hw⟩ :=
      fb _ (hD.preimage continuous_inr) ⟨y, h⟩ w
    refine ⟨sumSet ∅ B, sumSet_clopen isClopen_empty hB, ⟨Sum.inr z, hz⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro (u | v) hu
      · exact False.elim hu
      · exact hs.1 hu
    · exact fun hd => hs.2 (fun _ hu => hd hu)
    · intro k
      change a k ∅ + b k B = w k
      rw [hw, charge_zero (ha k), zero_add]

end Sum

/-- Combine the two old charge families and the ambient one. -/
def twinCharge (a₀ a₁ : K → Set X → ℚ) (a₂ : K → Set Y → ℚ) :
    K → Set (X ⊕ X ⊕ Y) → ℚ :=
  sumCharge a₀ (sumCharge a₁ a₂)

variable {a₀ a₁ : K → Set X → ℚ} {a₂ : K → Set Y → ℚ}

theorem twins_invariant (hU : IsClopen U)
    (h₀ : ∀ k, Invariant G.pairs (a₀ k)) (h₁ : ∀ k, Invariant G.pairs (a₁ k))
    (h₂ : ∀ k, ClopenCharge (a₂ k)) (k : K) :
    Invariant (G.twins hU).pairs (twinCharge a₀ a₁ a₂ k) := by
  refine sumCharge_invariant G.swapSides (G.disjointSum (isolated hU)) ?_
    (G.sumCharge_invariant _ h₁ ?_) k
  · intro j
    refine ⟨(h₀ j).1, fun r hr => ?_⟩
    have hs := G.swapSides.swapSides_pair hr
    rw [swapSides_invol] at hs
    exact ((h₀ j).2 _ hs).symm
  · intro j
    refine ⟨h₂ j, fun r hr => ?_⟩
    obtain ⟨i, _, _, he⟩ := hr
    change r.2 = id '' r.1 at he
    rw [he, Set.image_id]

theorem twins_fills
    (h₀ : ∀ k, Invariant G.pairs (a₀ k)) (h₁ : ∀ k, Invariant G.pairs (a₁ k))
    (h₂ : ∀ k, ClopenCharge (a₂ k)) (f₀ : Fills a₀) (f₁ : Fills a₁) (f₂ : Fills a₂) :
    Fills (twinCharge a₀ a₁ a₂) :=
  sumCharge_fills (fun j => (h₀ j).1) (sumCharge_clopen (fun j => (h₁ j).1) h₂) f₀
    (sumCharge_fills (fun j => (h₁ j).1) h₂ f₁ f₂)

theorem twinCharge_first
    (_h₀ : ∀ k, Invariant G.pairs (a₀ k)) (h₁ : ∀ k, Invariant G.pairs (a₁ k))
    (h₂ : ∀ k, ClopenCharge (a₂ k)) (k : K) (A : Set X) :
    twinCharge a₀ a₁ a₂ k (Sum.inl '' A) = a₀ k A :=
  sumCharge_inl _ (sumCharge_clopen (fun j => (h₁ j).1) h₂) k A

theorem twinCharge_second
    (h₀ : ∀ k, Invariant G.pairs (a₀ k)) (_h₁ : ∀ k, Invariant G.pairs (a₁ k))
    (h₂ : ∀ k, ClopenCharge (a₂ k)) (k : K) (A : Set X) :
    twinCharge a₀ a₁ a₂ k (Sum.inr '' (Sum.inl '' A)) = a₁ k A :=
  (sumCharge_inr (fun j => (h₀ j).1) _ k _).trans (sumCharge_inl _ h₂ k A)

theorem twinCharge_ambient
    (h₀ : ∀ k, Invariant G.pairs (a₀ k)) (h₁ : ∀ k, Invariant G.pairs (a₁ k))
    (_h₂ : ∀ k, ClopenCharge (a₂ k)) (k : K) (A : Set Y) :
    twinCharge a₀ a₁ a₂ k (Sum.inr '' (Sum.inr '' A)) = a₂ k A :=
  (sumCharge_inr (fun j => (h₀ j).1) _ k _).trans (sumCharge_inr (fun j => (h₁ j).1) _ k A)

/-- In the first copy the old right side is on the left, and vice versa. -/
theorem twinCharge_difference (hU : IsClopen U)
    (a₀ a₁ : K → Set X → ℚ) (a₂ : K → Set Y → ℚ) (k : K) :
    twinCharge a₀ a₁ a₂ k (G.twins hU).left - twinCharge a₀ a₁ a₂ k (G.twins hU).leftᶜ =
      (a₀ k G.leftᶜ - a₀ k G.left) - (a₁ k G.leftᶜ - a₁ k G.left) + (a₂ k U - a₂ k Uᶜ) := by
  change a₀ k G.leftᶜ + (a₁ k G.left + a₂ k U) -
    (a₀ k G.leftᶜᶜ + (a₁ k G.leftᶜ + a₂ k Uᶜ)) = _
  rw [compl_compl]
  ring

end Paper2.Graph
