import Paper7.RecurrentFill
import Paper7.ThresholdMedian

/-! # Paper 7 §§5.1, 7.1–7.3. Interior tests with signed slots

Using distinct unsigned pairs lets us choose each arrow direction
independently. The formulas apply to actual finite interiors, including
the prescribed targets and all the unused blank slots.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

variable {n i : ℕ}

theorem edge_ne_one (a : Slot) : edge a ≠ 1 := by
  obtain ⟨k,_|_⟩ := a
  · exact inv_ne_one.mpr (FreeGroup.of_ne_one k)
  · exact FreeGroup.of_ne_one k

theorem rev_invol : Involutive rev := by
  rintro ⟨a,b⟩
  simp [rev]

theorem rev_mem {s : Rule} {a : Slot} : rev a ∈ s.slots ↔ a ∈ s.slots := by
  simp [rev]

theorem incidence_bound {V : Finset Γ} {z : Raw} (h : Interior n V z)
    {v : Γ} (hv : v ∈ V) (i : ℕ) :
    (z (v,i)).out.card + (z (v,i)).inc.card ≤ 2 * (plan n i).width := by
  have dis : Disjoint ((z (v,i)).out.image rev) (z (v,i)).inc := by
    rw [Finset.disjoint_left]
    rintro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact h.sep _ hv _ _ hb
  rw [← slot_count,← Finset.card_image_of_injective _ rev_invol.injective,
    ← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  apply Finset.union_subset _ (h.valid _ hv _).2
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact rev_mem.mpr ((h.valid _ hv _).1 hb)

/-- A complete singleton interior. At all positive levels it sends a
chosen departure and receives no arrows. -/
theorem single (u : Star) (hu : counts n 0 u) (hv : fits (plan n 0) u)
    (sep : ∀ a ∈ u.out, rev a ∉ u.inc)
    (f : ℕ → Slot) (hf : ∀ i, 0 < i → f i ∈ (plan n i).slots) :
    ∃ z, Interior n {1} z ∧ z (1,0) = u ∧
      ∀ i, 0 < i → (z (1,i)).out = {f i} ∧ (z (1,i)).inc = ∅ := by
  let z : Raw := fun p => if p.2 = 0 then u else ⟨{f p.2},∅,false⟩
  refine ⟨z,?_,by simp [z],fun i hi => by simp [z,hi.ne']⟩
  constructor
  · intro v _ i
    by_cases eq : i = 0
    · simpa [z,eq] using hu
    · simp [counts,z,eq]
  · intro v _ i
    by_cases eq : i = 0
    · simpa [z,eq] using hv
    · simpa [fits,z,eq] using hf _ (Nat.pos_of_ne_zero eq)
  · intro v _ i
    by_cases eq : i = 0
    · simpa [z,eq] using sep
    · simp [z,eq]
  · intro v hv a ha
    rw [Finset.mem_singleton] at hv ha
    exact (edge_ne_one a (by simpa [hv] using ha)).elim
  · intro v _ i hi h
    simp [z,hi.ne'] at h

def signed (g : Threshold.Palette n → Bool) (i : Threshold.Palette n) : Slot :=
  (i.val,g i)

theorem signed_inj (g : Threshold.Palette n → Bool) : Injective (signed g) :=
  fun _ _ h => Fin.ext (congrArg Prod.fst h)

theorem signed_valid (g : Threshold.Palette n → Bool) (I : Finset (Threshold.Palette n)) :
    I.image (signed g) ⊆ (plan n 0).slots := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  simpa [base,Rule.stop,signed] using i.isLt

theorem signed_singleton (I O : Finset (Threshold.Palette n))
    (hI : I.card = n) (hO : O.card = n+1) (dis : Disjoint I O)
    (a b : Threshold.Palette n → Bool)
    (f : ℕ → Slot) (hf : ∀ i, 0 < i → f i ∈ (plan n i).slots) :
    ∃ z, Interior n {1} z ∧ (z (1,0)).inc = I.image (signed a) ∧
      (z (1,0)).out = O.image (signed b) ∧
      ∀ i, 0 < i → (z (1,i)).out = {f i} ∧ (z (1,i)).inc = ∅ := by
  let u : Star := ⟨O.image (signed b),I.image (signed a),false⟩
  have sizes : counts n 0 u := by
    simp [counts,u,Finset.card_image_of_injective _ (signed_inj _),hI,hO]
  have sep (s) (hs : s ∈ u.out) : rev s ∉ u.inc := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    have : j = i := Fin.ext (congrArg Prod.fst e)
    exact Finset.disjoint_left.mp dis (this ▸ hj) hi
  obtain ⟨z,hz,eq,pos⟩ := single u sizes ⟨signed_valid _ _,signed_valid _ _⟩ sep f hf
  exact ⟨z,hz,by rw [eq],by rw [eq],pos⟩

def upperSlot (j : ℕ) (g : Fin (plan n j).width → Bool) (i : Fin (plan n j).width) :
    Slot := ((plan n j).start + i.val,g i)

theorem upperSlot_valid (g : Fin (plan n i).width → Bool) (t : Fin (plan n i).width) :
    upperSlot i g t ∈ (plan n i).slots := by
  simp [upperSlot,Rule.stop]

theorem upperSlot_inj (g : Fin (plan n i).width → Bool) : Injective (upperSlot i g) :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Prod.fst e))

/-- Distinct unsigned pairs avoid a conflict for every choice of signs.
In particular this permits both the single arrival and the entire
collection of expensive pairs in the same prescribed target test. -/
theorem signed_target (hn : 2 ≤ n) (pos : 0 < i)
    (out : Γ → ℕ → Slot) (valid : ∀ v j, out v j ∈ (plan n j).slots)
    (a b : Fin (plan n i).width → Bool)
    (r : Fin (plan n i).width) (reserved : out 1 i = upperSlot i b r)
    (I : Finset (Fin (plan n i).width)) (avoid : r ∉ I) :
    ∃ z, Interior n (vertices (plan n i).patch) z ∧ (plan n i).target z 1 ∧
      ∀ v j, i ≤ j → (z (v,j)).out = {out v j} ∧
        (z (v,j)).inc = if v = 1 ∧ j = i then I.image (upperSlot i a) else ∅ := by
  apply many_arrivals hn pos out valid
  · intro s hs
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
    exact upperSlot_valid _ _
  · rw [reserved]
    intro h
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp h
    have : t = r := Fin.ext (Nat.add_left_cancel (congrArg Prod.fst e))
    exact avoid (this ▸ ht)

end Paper7.Recurrent