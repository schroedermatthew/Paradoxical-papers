import Paper7.BarrierDistance

/-! # Paper 7 §12. Distances to complete sections

A word acts from right to left. The distance is defined by minimizing the
length of a word reaching the specified set.
-/

open Classical Set Function
noncomputable section

namespace Paper7.Barrier

variable {C Y Z : Type} {step : C → Y → Y} {other : C → Z → Z}
  {A : Set Y} {B : Set Z}

def Complete (step : C → Y → Y) (A : Set Y) : Prop :=
  ∀ x : Y, ∃ w : List C, w.foldr step x ∈ A

namespace Complete

theorem has_length (h : Complete step A) (x : Y) :
    ∃ m : ℕ, ∃ w : List C, w.length = m ∧ w.foldr step x ∈ A := by
  obtain ⟨w,hw⟩ := h x
  exact ⟨_,w,rfl,hw⟩

def dist (h : Complete step A) (x : Y) : ℕ := Nat.find (h.has_length x)

theorem shortest (h : Complete step A) (x : Y) :
    ∃ w : List C, w.length = h.dist x ∧ w.foldr step x ∈ A := Nat.find_spec (h.has_length x)

theorem minimal (h : Complete step A) (x : Y) (w : List C) (hw : w.foldr step x ∈ A) :
    h.dist x ≤ w.length := Nat.find_min' (h.has_length x) ⟨w,rfl,hw⟩

theorem zero (h : Complete step A) (x : Y) : h.dist x = 0 ↔ x ∈ A := by
  constructor
  · intro e
    obtain ⟨w,he,hw⟩ := h.shortest x
    obtain rfl := List.length_eq_zero_iff.mp (he.trans e)
    exact hw
  · exact fun hx => Nat.eq_zero_of_le_zero (h.minimal x [] hx)

theorem distance (h : Complete step A) : GraphDistance step h.dist where
  upper i x := by
    obtain ⟨w,he,hw⟩ := h.shortest (step i x)
    simpa [he] using h.minimal x (w ++ [i]) (by simpa using hw)
  closer x hx := by
    obtain ⟨w,he,hw⟩ := h.shortest x
    cases w using List.reverseRecOn with
    | nil => simp at he; omega
    | append_singleton w i =>
      simp only [List.length_append,List.length_singleton] at he
      have h₁ := h.minimal (step i x) w (by simpa using hw)
      obtain ⟨u,eq,hit⟩ := h.shortest (step i x)
      have h₂ := h.minimal x (u ++ [i]) (by simpa using hit)
      simp only [List.length_append,List.length_singleton] at h₂
      exact ⟨i,by omega⟩

/-- The test uses a countable union over words. Finite alphabets require
only finitely many words for any particular radius. -/
theorem measurable [MeasurableSpace Y] [Countable C]
    (h : Complete step A) (ha : MeasurableSet A) (hs : ∀ i, Measurable (step i)) :
    Measurable h.dist := by
  have word (w : List C) : Measurable (fun x => w.foldr step x) := by
    induction w with
    | nil => exact measurable_id
    | cons i w ih => exact (hs i).comp ih
  have le (m : ℕ) : MeasurableSet {x | h.dist x ≤ m} := by
    have eq : {x | h.dist x ≤ m} =
        ⋃ w : List C, ⋃ (_ : w.length ≤ m), (fun x => w.foldr step x) ⁻¹' A := by
      ext x
      constructor
      · intro hx
        obtain ⟨w,he,hw⟩ := h.shortest x
        exact mem_iUnion₂.mpr ⟨w,he.trans_le hx,hw⟩
      · intro hx
        obtain ⟨w,he,hw⟩ := mem_iUnion₂.mp hx
        exact (h.minimal x w hw).trans he
    rw [eq]
    exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => ha.preimage (word w)
  intro S _
  have eq : h.dist ⁻¹' S = ⋃ m ∈ S, {x | h.dist x ≤ m} \
      (⋃ j < m, {x | h.dist x ≤ j}) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_sdiff,mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨_,hx,le_rfl,by rintro ⟨j,hj,hx⟩; omega⟩
    · rintro ⟨m,hm,hx,hj⟩
      have he : h.dist x = m := le_antisymm hx
        (le_of_not_gt fun he => hj ⟨_,he,le_rfl⟩)
      rwa [he]
  rw [eq]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
    (le m).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => le j)

/-- Equivariance preserves both the word and its length, even if the
map to the second space fails to be injective. -/
theorem word_map (φ : Y → Z) (e : ∀ i x, φ (step i x) = other i (φ x))
    (w : List C) (x : Y) : φ (w.foldr step x) = w.foldr other (φ x) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.foldr_cons, List.foldr_cons,e,ih]

theorem pull (h : Complete other B) (φ : Y → Z)
    (e : ∀ i x, φ (step i x) = other i (φ x)) : Complete step (φ ⁻¹' B) := by
  intro x
  obtain ⟨w,hw⟩ := h (φ x)
  exact ⟨w,by rw [mem_preimage,word_map φ e]; exact hw⟩

theorem dist_map (h : Complete step A) (k : Complete other B)
    (φ : Y → Z) (e : ∀ i x, φ (step i x) = other i (φ x)) (he : A = φ ⁻¹' B)
    (x : Y) : k.dist (φ x) = h.dist x := by
  apply le_antisymm
  · obtain ⟨w,eq,hw⟩ := h.shortest x
    rw [he,mem_preimage,word_map φ e] at hw
    exact (k.minimal _ w hw).trans_eq eq
  · obtain ⟨w,eq,hw⟩ := k.shortest (φ x)
    exact (h.minimal x w (by rw [he,mem_preimage,word_map φ e]; exact hw)).trans_eq eq

end Complete
end Paper7.Barrier
