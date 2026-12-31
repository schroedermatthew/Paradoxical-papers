import Paper2.Blocks

/-! §§10.4–10.6. Count the entries on the actual color palette. In the
asymmetric construction the changed initial map and the changed last
output have opposite effects on each of the two right sheets. -/

noncomputable section
open Classical

namespace Paper2

abbrev Entry (t : ℕ) := Fin t × Option (Fin t)
abbrev BlockPalette (d t : ℕ) := Bool ⊕ (Fin (d-t-2) ⊕ (Fin d × Entry t))

variable {V : Type} {d t : ℕ}

namespace BlockPalette

private theorem one_change {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (i : Fin n) (h : ∀ j, p j ↔ j = i) (a c : ℕ) :
    (∑ j, if p j then a else c) = (n - 1) * c + a := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, if p j then a else c) =
      ∑ _j ∈ Finset.univ.erase i, c :=
    Finset.sum_congr rfl fun j hj => ite_eq_right (mt (h j).mp (Finset.mem_erase.mp hj).1)
  rw [he,ite_eq_left ((h i).mpr rfl)]
  simp

private theorem piece_count (piece : V → Option ℕ) (Z : Set V)
    (hz : ∀ x, piece x = none ↔ x ∈ Z) (hp : ∀ x j, piece x = some j → j < d)
    (x : V) :
    (∑ j : Fin d, if piece x = some j.val then t else 0) = if x ∈ Z then 0 else t := by
  cases h : piece x with
  | none => simp [(hz x).mp h]
  | some r =>
    have hne : x ∉ Z := fun a => by have := (hz x).mpr a; simp [h] at this
    rw [ite_eq_right hne]
    let i : Fin d := ⟨r,hp x r h⟩
    have he : ∀ j : Fin d, some r = some j.val ↔ j = i := fun j => by
      simp [Fin.ext_iff,i,eq_comm]
    simpa using one_change (fun j : Fin d => some r = some j.val) i he t 0

private theorem layer_count (b : Bool) (hb : b = true → 0 < d-t-2)
    (Y Z : Set V) (x : V) :
    (∑ i : Fin (d-t-2), if x ∈ (if b = true ∧ i.val = 0 then Y else Z) then 0 else 1) =
      if b then (d-t-2-1) * (if x ∈ Z then 0 else 1) + (if x ∈ Y then 0 else 1)
      else (d-t-2) * (if x ∈ Z then 0 else 1) := by
  cases b with
  | false => simp
  | true =>
    let i : Fin (d-t-2) := ⟨0,hb rfl⟩
    have he := one_change (fun j : Fin (d-t-2) => j.val = 0) i
      (fun j => by simp [Fin.ext_iff,i]) (if x ∈ Y then 0 else 1) (if x ∈ Z then 0 else 1)
    simp only [true_and,ite_true]
    rw [← he]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases a : j.val = 0 <;> simp [a]

private theorem last_count (b : Bool) (hd : 0 < d) (Y Z : Set V) (x : V) :
    (∑ j : Fin d, if x ∈ (if b = true ∧ j.val+1 = d then Y else Z) then 1 else 0) =
      if b then (d-1) * (if x ∈ Z then 1 else 0) + (if x ∈ Y then 1 else 0)
      else d * (if x ∈ Z then 1 else 0) := by
  cases b with
  | false => simp
  | true =>
    let i : Fin d := ⟨d-1,by omega⟩
    have he := one_change (fun j : Fin d => j.val + 1 = d) i
      (fun j => by rw [Fin.ext_iff]; change _ ↔ _ = d-1; omega)
      (if x ∈ Y then 1 else 0) (if x ∈ Z then 1 else 0)
    simp only [true_and,ite_true]
    rw [← he]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases a : j.val+1 = d <;> simp [a]

def row (j : Fin d) (e : Entry t) : BlockPalette d t := .inr (.inr (j,e))

theorem sum_row (j : Fin d) (f : BlockPalette d t → ℕ) :
    (∑ i, @ite ℕ (i ∈ Set.range (row (t := t) j)) (Classical.propDecidable _) (f i) 0) =
      ∑ e, f (row j e) := by
  symm
  apply Fintype.sum_of_injective (row j) (by intro i k h; simpa [row] using h)
  · exact fun i hi => ite_eq_right hi
  · exact fun i => (ite_eq_left (Set.mem_range_self i)).symm

end BlockPalette

open BlockPalette
variable [TopologicalSpace V]

/-- §§10.4–10.6. All blocks used for the first band have the original
counts. When the last output is assigned to Y, t = 2 and d ≥ 5, so the
last block lies beyond the first three. -/
theorem block_counts [NeZero d] (ht : 2 ≤ t) (hd : max (t+2) (2*t-1) ≤ d)
    (b : Bool) (hb : b = true → t = 2 ∧ 5 ≤ d)
    (G : Graph V (BlockPalette d t)) (Y Z : Set V)
    (hdis : Disjoint Y Z) (hs : G.leftᶜ = Y ∪ Z) (piece : V → Option ℕ)
    (hl : IsLocallyConstant piece) (hz : ∀ x, piece x = none ↔ x ∈ Z)
    (hp : ∀ x j, piece x = some j → j < d)
    (hbool : ∀ i, G.active (.inl i) = G.left ∪ Y)
    (hpair : ∀ x, x ∈ G.active (.inl false) → piece (G.turn (.inl false) x) = piece x)
    (hextra : ∀ i : Fin (d-t-2),
      G.active (.inr (.inl i)) = G.left ∪ (if b = true ∧ i.val = 0 then Z else Y))
    (hslots : ∀ (j : Fin d) (x : V),
      (∑ e : Entry t, G.unitLoad x (.inr (.inr (j,e)))) =
        (if piece x = some j.val then t else 0) +
        (if x ∈ (if b = true ∧ j.val+1 = d then Y else Z) then 1 else 0)) :
    G.Regular d ∧ Nonempty (BlockData G t d) := by
  have part (x : V) : (x ∈ G.left ∪ Y ↔ x ∉ Z) ∧ (x ∈ G.left ∪ Z ↔ x ∉ Y) := by
    have he : x ∉ G.left ↔ x ∈ Y ∨ x ∈ Z := by
      change x ∈ G.leftᶜ ↔ _
      rw [hs]
      rfl
    have hn : x ∈ Y → x ∉ Z := fun h => Set.disjoint_left.mp hdis h
    simp only [Set.mem_union]
    tauto
  constructor
  · intro x
    have hb0 (i : Bool) : G.unitLoad x (.inl i) = if x ∈ Z then 0 else 1 := by
      simp [Graph.unitLoad,hbool,(part x).1]
    have he (i : Fin (d-t-2)) : G.unitLoad x (.inr (.inl i)) =
        if x ∈ (if b = true ∧ i.val = 0 then Y else Z) then 0 else 1 := by
      by_cases a : b = true ∧ i.val = 0 <;>
        simp [Graph.unitLoad,hextra,a,(part x).1,(part x).2]
    have hb' : b = true → 0 < d-t-2 := by
      intro a
      obtain ⟨rfl,hle⟩ := hb a
      omega
    rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [hb0,he,hslots,Finset.sum_add_distrib]
    rw [piece_count piece Z hz hp,layer_count b hb' Y Z x,last_count b (NeZero.pos d) Y Z x]
    cases b
    · by_cases hZ : x ∈ Z <;> simp [hZ]
      omega
    · have hpos := hb' rfl
      by_cases hZ : x ∈ Z <;> by_cases hY : x ∈ Y <;> simp [hZ,hY] <;> omega
  · let colors (j : ℕ) : Set (BlockPalette d t) :=
      if h : j < d then Set.range (row ⟨j,h⟩) else ∅
    refine ⟨⟨piece,hl,.inl false,?_,hpair,colors,?_⟩⟩
    · intro x
      rw [hbool]
      exact (part x).1.trans (not_congr (hz x).symm)
    · intro j hj x
      have h : j < d := (lt_min_iff.mp hj).2
      have hlast : ¬(b = true ∧ j+1 = d) := by
        rintro ⟨htrue,hlast⟩
        have := hb htrue
        omega
      have hc : colors j = Set.range (row (t := t) ⟨j,h⟩) := dite_eq_left h
      rw [hc]
      refine (sum_row ⟨j,h⟩ (G.unitLoad x)).trans ?_
      change (∑ e : Entry t, G.unitLoad x (.inr (.inr (⟨j,h⟩,e)))) = _
      rw [hslots]
      simp only [ite_eq_right hlast,← hz x]
      cases piece x <;> simp [blockDegree]

end Paper2
