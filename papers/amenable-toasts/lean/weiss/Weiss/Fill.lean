import Weiss.ExtensionSpec

/-!
# Filling partial rows

A center assigned on a set of occupied points extends to their entire
one-step neighborhood. All occupied neighbors of the same point agree
because the input controls two steps. The list of vacant slots is unchanged.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset FOne

namespace Weiss
namespace Fill

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

/-- Inspect the finitely many moves in a fixed order. Use the first
occupied neighbor's center if one exists and keep the point otherwise. -/
private theorem select_center (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (S : Finset G) {A : X → Prop} {z : X → X}
    (hA : MeasurableSet {x | A x}) (hz : Measurable z) :
    ∃ w : X → X, Measurable w ∧ ∀ x,
      (∃ g ∈ S, A (g • x) ∧ w x = z (g • x)) ∨
      (w x = x ∧ ∀ g ∈ S, ¬ A (g • x)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, measurable_id, fun x => .inr ⟨rfl, by simp⟩⟩
  | @insert g S _ ih =>
    obtain ⟨w, hw, hsel⟩ := ih
    refine ⟨fun x => if A (g • x) then z (g • x) else w x,
      Measurable.ite (hA.preimage (hm g)) (hz.comp (hm g)) hw, ?_⟩
    intro x
    by_cases hg : A (g • x)
    · simp only [if_pos hg]
      exact .inl ⟨g, mem_insert_self .., hg, rfl⟩
    simp only [if_neg hg]
    rcases hsel x with ⟨k, hk, hA', he⟩ | ⟨he, h⟩
    · exact .inl ⟨k, mem_insert_of_mem hk, hA', he⟩
    · exact .inr ⟨he, by simpa only [forall_mem_insert] using And.intro hg h⟩

/-- The extension is constant on the S-neighborhood of every old member,
with a uniform bound on its displacement. -/
private theorem fill_column (hm : ∀ g : G, Measurable (fun x : X => g • x))
    {S D : Finset G} (hs : SymmMoves S) {A : X → Prop} {z : X → X}
    (hA : MeasurableSet {x | A x}) (hz : Measurable z)
    (hd : ∀ x, A x → Adj D x (z x))
    (he : ∀ x y, Adj (S ^ 2) x y → A x → A y → z x = z y) :
    ∃ w : X → X, Measurable w ∧ (∀ x, Adj (insert 1 (D * S)) x (w x)) ∧
      ∀ x, A x → ∀ y, Adj S x y → w x = w y := by
  obtain ⟨w, hw, hsel⟩ := select_center hm S hA hz
  refine ⟨w, hw, ?_, ?_⟩
  · intro x
    rcases hsel x with ⟨g, hg, ha, e⟩ | ⟨e, _⟩
    · obtain ⟨k, hk, ek⟩ := hd _ ha
      exact ⟨k * g, mem_insert_of_mem (mul_mem_mul hk hg), by rw [mul_smul, ek, e]⟩
    · exact ⟨1, mem_insert_self .., by rw [one_smul, e]⟩
  intro x hx
  have agree (y : X) (hy : Adj S x y) : w y = z x := by
    obtain ⟨g, hg, rfl⟩ := hy
    rcases hsel (g • x) with ⟨k, hk, ha, e⟩ | ⟨_, hnone⟩
    · have hxy : Adj (S ^ 2) x (k • (g • x)) :=
        ⟨k * g, by rw [pow_two]; exact mul_mem_mul hk hg, mul_smul k g x⟩
      exact e.trans (he _ _ hxy hx ha).symm
    · exact (hnone g⁻¹ (hs.2 g hg) (by rwa [inv_smul_smul])).elim
  exact fun y hy => (agree x ⟨1, hs.1, one_smul G x⟩).trans (agree y hy).symm

end Fill

open Fill in
/-- Filling the columns does not increase the bound on vacant slots.
Beyond the requested row length all centers are the identity. -/
theorem fixedRows_of_partial {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {S : Finset G} {C H : ℕ} (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hs : FOne.SymmMoves S)
    (hrows : ∀ Q : ℕ, Nonempty (PartialRows (S ^ 2) X Q C H)) :
    FixedRows S X C H := by
  intro Q
  obtain ⟨⟨D, A, z, hA, hz, hd, he, hcap⟩⟩ := hrows Q
  choose w hw hdisp hpad using fun i c =>
    fill_column hm hs (hA i c) (hz i c) (hd i c) (he i c)
  let center (j : ℕ) (c : Fin C) : X → X := if hj : j < Q then w ⟨j, hj⟩ c else id
  let ok (x : X) (j : ℕ) := ∃ hj : j < Q, ¬ ∃ c, A ⟨j, hj⟩ c x
  refine ⟨insert 1 (D * S), center, ok, ?_, ?_, ?_, ?_, ?_⟩
  · intro j c
    unfold center
    split
    · exact hw _ _
    · exact measurable_id
  · intro j c x
    unfold center
    split
    · exact hdisp _ _ _
    · exact ⟨1, mem_insert_self .., one_smul G x⟩
  · intro j
    by_cases hj : j < Q
    · have e : {x | ok x j} = {x | ¬ ∃ c, A ⟨j, hj⟩ c x} := by
        ext x
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
      rw [e]
      exact (Walk.ex (hA ⟨j, hj⟩)).compl
    · simp [ok, hj]
  · intro x
    refine (card_le_card_of_surjOn Fin.val ?_).trans (hcap x)
    intro j hj
    simp only [mem_coe, mem_filter] at hj
    obtain ⟨hjQ, h⟩ := hj.2
    exact ⟨⟨j, hjQ⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  · intro x j hj h
    have active : ∃ c, A ⟨j, hj⟩ c x := by
      by_contra hn
      exact h ⟨hj, hn⟩
    obtain ⟨c, hc⟩ := active
    refine ⟨c, ?_⟩
    simp only [center, dif_pos hj]
    exact hpad _ _ x hc

end Weiss
