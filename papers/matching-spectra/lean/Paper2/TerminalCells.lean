import Mathlib.Data.Fin.Tuple.Basic
import Paper2.RootedLevels

/-! §§6.1–6.2. Complete any terminal list by appending its deficit.
Reserve a missing color at each terminal, giving priority
to the last color. A second missing color witnesses every required cell. -/
noncomputable section
open Classical
namespace Paper2.Rooted.Rows
variable {d m : ℕ} {β : Type} (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m)
local notation "L" => layered w hd hm

/-- A terminal list omits exactly two colors. -/
theorem missing_colors {h : ℕ} (C : Fin h → Fin (h+2)) (hc : Function.Injective C) :
    (Finset.univ \ Finset.univ.image C).card = 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hc]
  simp

/-- Each unused color can carry the deficit in the discarded last slot.
All the other slots are the original terminal star. -/
theorem complete_terminal {h : ℕ} (C : Fin h → Fin (h+2)) (v : Fin h → β → ℕ)
    (hc : Function.Injective C) (hv : ∑ i, v i ≤ w) (c : Fin (h+2)) (hm : c ∉ Set.range C) :
    ∃ R : Row (h+1) w, R.color ∘ Fin.castSucc = C ∧ R.vector ∘ Fin.castSucc = v ∧
      R.color (Fin.last h) = c ∧ R.vector (Fin.last h) = w - ∑ i, v i := by
  refine ⟨⟨Fin.snoc C c, Fin.snoc v (w - ∑ i, v i),
    Fin.snoc_injective_of_injective hc hm, ?_⟩, Fin.snoc_comp_castSucc,
    Fin.snoc_comp_castSucc, by simp, by simp⟩
  rw [Fin.sum_univ_castSucc]
  simp [add_tsub_cancel_of_le hv]

def third {q : ℕ} (hq : 2 ≤ q) : Fin (q+1) := ⟨2,Nat.lt_succ_of_le hq⟩

private def eligible (s : Stage d m × Row d w) : Finset (Fin (d+1)) :=
  Finset.univ.filter fun i => i ≠ third hd ∧ ¬(L).seen s i

def reserve (s : Stage d m × Row d w) : Fin (d+1) :=
  let U := eligible w hd hm s
  if Fin.last d ∈ U then Fin.last d else if h : U.Nonempty then U.min' h else Fin.last d

theorem active_color (x : (L).rules.Full) (i : Fin (d+1)) (hi : x ∈ (L).graph.active i) :
    i ∈ Set.range ((L).state x).2.color := by
  obtain ⟨k,⟨j,hj⟩,hk⟩ := hi
  have hl : (L).live ((L).entry ((L).state x) j) := hj.symm ▸ k.property.1
  have he := (L).agrees _ j hl
  rw [hj,hk] at he
  exact ⟨j,he.symm⟩

theorem reserved (x : (L).rules.Full) (hx : x ∈ terminal w hd hm) :
    reserve w hd hm ((L).state x) ≠ third hd ∧
    x ∉ (L).graph.active (reserve w hd hm ((L).state x)) := by
  let s := (L).state x
  have hu : (eligible w hd hm s).Nonempty := by
    have hmiss : ¬ Function.Surjective s.2.color := fun h => by
      have he := Fintype.card_le_of_surjective _ h
      simp at he
    obtain ⟨c,hc⟩ := not_forall.mp hmiss
    by_cases h : c = third hd
    · let j := s.1.pivot hd
      refine ⟨s.2.color j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
      · exact fun e => hc ⟨j,e.trans h.symm⟩
      · exact fun h => (slot_used w hd hm x j).mp h ⟨hx,rfl⟩
    · exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,
        fun hi => hc (active_color w hd hm x c hi)⟩⟩
  have h : reserve w hd hm s ∈ eligible w hd hm s := by
    dsimp only [reserve]
    split
    · assumption
    · exact Finset.min'_mem _ hu
  unfold eligible at h
  obtain ⟨_,he⟩ := Finset.mem_filter.mp h
  exact he

theorem priority (hd' : 3 ≤ d) (x : (L).rules.Full) (h : x ∉ (L).graph.active (Fin.last d)) :
    reserve w hd hm ((L).state x) = Fin.last d := by
  have hn : Fin.last d ≠ third hd := by
    intro he
    have ht : d = 2 := congrArg Fin.val he
    omega
  have hu : Fin.last d ∈ eligible w hd hm ((L).state x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,h⟩
  exact ite_eq_left hu

variable {γ δ : Type} (n : γ → ℕ) (g : δ → ℕ)
local notation "W" => Sum.elim n g
local notation "T" => layered W hd hm

def cell (c : Fin (d+1)) (z : δ → ℕ) : Set (T).rules.Full :=
  {x | x ∈ terminal W hd hm ∧ reserve W hd hm ((T).state x) = c ∧
    (fun i => deficit W hd hm x (.inr i)) = z}

theorem cell_clopen (c : Fin (d+1)) (z : δ → ℕ) : IsClopen (cell hd hm n g c z) := by
  let U := {s : Stage d m × Row d W | s.1.level = 2*m ∧
    reserve W hd hm s = c ∧ (fun i => s.2.vector (s.1.pivot hd) (.inr i)) = z}
  have he : cell hd hm n g c z = (T).state ⁻¹' U := by
    ext x
    by_cases hx : x ∈ terminal W hd hm
    · change _ ∧ _ ∧ _ ↔ x ∈ terminal W hd hm ∧ _ ∧ _
      simp only [deficit,ite_eq_left hx]
    · exact iff_of_false (fun h => hx h.1) (fun h => hx h.1)
  rw [he]
  exact (isClopen_discrete U).preimage (T).lc_state.continuous

theorem cell_nonempty [Finite γ] [Finite δ] (c : Fin (d+1)) (hc : c ≠ third hd)
    (z : δ → ℕ) (hz : z ≤ g) : (cell hd hm n g c z).Nonempty := by
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hc
  have hl : Sum.elim n z ≤ W := by
    rintro (_ | i)
    · exact le_rfl
    · exact hz i
  obtain ⟨f,hf,hs⟩ := exists_full_row hd a hl
  let R : Row d W := ⟨(third hd).succAbove,f,(third hd).succAbove_right_injective,hs⟩
  let s : Stage d m := ⟨some (true,⟨m-1,by omega⟩,a)⟩
  obtain ⟨x,hx,_⟩ := (T).rules.exists_full (T).extend (s,R) (fun _ => false)
  change (T).state x = (s,R) at hx
  have ht : x ∈ terminal W hd hm := by
    change ((T).state x).1.level = 2*m
    rw [hx]
    change 2 * (m-1+1) = _
    omega
  refine ⟨x,ht,?_,?_⟩
  · obtain ⟨hne,hoff⟩ := reserved W hd hm x ht
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hne
    have he : (T).showColor ((T).state x) j = reserve W hd hm ((T).state x) := by
      rw [hx] at hj ⊢
      exact hj
    rw [← he] at hoff
    have hm' := of_not_not (mt (slot_used W hd hm x j).mpr hoff)
    have : j = a := by rw [hx] at hm'; exact hm'.2
    exact hj.symm.trans (this ▸ ha : (third hd).succAbove j = c)
  · funext i
    rw [deficit,ite_eq_left ht,hx]
    exact congrFun hf (.inr i)

end Paper2.Rooted.Rows
