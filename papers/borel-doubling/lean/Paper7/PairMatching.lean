import Mathlib.Data.Finset.Sort
import Paper7.PairPast

/-!
# Paper 7, §8.2. A two-step word pairing every point

An even list pairs adjacent positions. In each list the last position, when needed,
is the parent. A point can belong to only one such list.
-/

noncomputable section
open Classical

namespace Paper7.Pairing

variable {I X : Type*} [LinearOrder I]

private def swapIndex {n : ℕ} (h : n % 2 = 0) (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split <;> omega⟩

private theorem swap_twice {n : ℕ} (h : n % 2 = 0) (i : Fin n) :
    swapIndex h (swapIndex h i) = i := by
  ext
  simp only [swapIndex]
  split_ifs <;> omega

private theorem swap_ne {n : ℕ} (h : n % 2 = 0) (i : Fin n) :
    swapIndex h i ≠ i := by
  intro he
  have := congrArg Fin.val he
  simp only [swapIndex] at this
  split_ifs at this <;> omega

local instance optionOrder : LinearOrder (Option I) := inferInstanceAs (LinearOrder (WithTop I))

/-- Append the vertex itself just when the odd-child list has odd length. -/
def cell (s : Finset I) : Finset (Option I) :=
  if s.card % 2 = 0 then s.image some else insert none (s.image some)

@[simp] theorem none_cell {s : Finset I} : none ∈ cell s ↔ s.card % 2 ≠ 0 := by
  unfold cell
  split <;> simp_all

@[simp] theorem some_cell {s : Finset I} {i : I} : some i ∈ cell s ↔ i ∈ s := by
  unfold cell
  split <;> simp

theorem even_cell (s : Finset I) : (cell s).card % 2 = 0 := by
  have h : (s.image some).card = s.card :=
    Finset.card_image_of_injective s (fun _ _ h => Option.some.inj h)
  unfold cell
  split
  · omega
  · rw [Finset.card_insert_of_notMem (by simp)]
    omega

/-- Exchange adjacent positions of the ordered list. -/
private def swapList {α : Type*} [LinearOrder α] (c : Finset α) (hc : c.card % 2 = 0) (j : α) : α :=
  if h : j ∈ c then
    let e := c.orderIsoOfFin rfl
    (e (swapIndex hc (e.symm ⟨j, h⟩))).val
  else j

private theorem swapList_spec {α : Type*} [LinearOrder α] (c : Finset α) (hc : c.card % 2 = 0) (j : α) (hj : j ∈ c) :
    swapList c hc j ∈ c ∧ swapList c hc j ≠ j ∧ swapList c hc (swapList c hc j) = j := by
  let e := c.orderIsoOfFin rfl
  let u : c := ⟨j, hj⟩
  let v := e (swapIndex hc (e.symm u))
  have he : swapList c hc j = v.val := by rw [swapList, dite_eq_left hj]
  rw [he]
  refine ⟨v.property, fun h => ?_, ?_⟩
  · have h' : v = u := Subtype.ext h
    apply swap_ne hc (e.symm u)
    simpa [v] using congrArg e.symm h'
  · rw [swapList, dite_eq_left v.property]
    change (e (swapIndex hc (e.symm v))).val = u.val
    simp [v, swap_twice]

def exchange (s : Finset I) (j : Option I) : Option I :=
  swapList (cell s) (even_cell s) j

theorem exchange_spec (s : Finset I) (j : Option I) (hj : j ∈ cell s) :
    exchange s j ∈ cell s ∧ exchange s j ≠ j ∧ exchange s (exchange s j) = j :=
  swapList_spec _ (even_cell s) _ hj

/-- A word with an optional step to the parent followed by an optional inverse step. -/
abbrev Word (I : Type*) := Option I × Option I

def go (g : I → X ≃ X) : Option I → X → X
  | none => id
  | some i => g i

def back (g : I → X ≃ X) : Option I → X → X
  | none => id
  | some i => (g i).symm

def eval (g : I → X ≃ X) (w : Word I) (x : X) : X :=
  back g w.2 (go g w.1 x)

def slot (a : X → I) (c : X → Finset I) (x : X) : Option I :=
  if (c x).card % 2 = 0 then some (a x) else none

def route (g : I → X ≃ X) (a : X → I) (c : X → Finset I) (x : X) : Word I :=
  let j := slot a c x
  (j, exchange (c (go g j x)) j)

variable [Fintype I]

/-- §8.2. A child's slot is in the parent's list exactly when its own list
has even length and it chose that very outgoing arrow. -/
theorem mem_oddChildren (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (x : X) (i : I) :
    i ∈ oddChildren g a x ↔ a ((g i).symm x) = i ∧
      (oddChildren g a ((g i).symm x)).card % 2 = 0 := by
  rw [oddChildren, Finset.mem_filter, mem_inputs, past_odd g a r hr]

/-- The point belongs to the cell indicated by its own slot. -/
theorem slot_mem (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (x : X) :
    let c := oddChildren g a
    let j := slot a c x
    j ∈ cell (c (go g j x)) := by
  dsimp only [slot]
  split
  · rename_i h
    rw [some_cell, mem_oddChildren g a r hr]
    simp [go, h]
  · rename_i h
    exact none_cell.mpr h

/-- Conversely, reading the slot of a cell member recovers its index. -/
theorem slot_back (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (z : X) (j : Option I)
    (hj : j ∈ cell (oddChildren g a z)) :
    slot a (oddChildren g a) (back g j z) = j := by
  cases j with
  | none => exact ite_eq_right (none_cell.mp hj)
  | some i =>
    obtain ⟨ha, he⟩ := (mem_oddChildren g a r hr z i).mp (some_cell.mp hj)
    simp [slot, back, ha, he]

/-- §8.2. The parent/child formula is a perfect matching on the entire space.
The word has at most two letters in the symmetric family. -/
theorem pairing (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) :
    let m := fun x => eval g (route g a (oddChildren g a) x) x
    Function.Involutive m ∧ ∀ x, m x ≠ x := by
  intro m
  suffices h : ∀ x, m (m x) = x ∧ m x ≠ x from ⟨fun x => (h x).1, fun x => (h x).2⟩
  intro x
  let c := oddChildren g a
  let j := slot a c x
  let z := go g j x
  let k := exchange (c z) j
  obtain ⟨hk, hn, he⟩ := exchange_spec (c z) j (slot_mem g a r hr x)
  have hm : m x = back g k z := rfl
  have hs : slot a c (m x) = k := slot_back g a r hr z k hk
  constructor
  · change back g (exchange (c (go g (slot a c (m x)) (m x))) (slot a c (m x)))
      (go g (slot a c (m x)) (m x)) = x
    have hz : go g k (m x) = z := by rw [hm]; cases k <;> simp [go, back]
    rw [hs, hz, show exchange (c z) k = j from he]
    change back g j (go g j x) = x
    cases j <;> simp [go, back]
  · intro hx
    rw [hx] at hs
    exact hn hs.symm

end Paper7.Pairing

