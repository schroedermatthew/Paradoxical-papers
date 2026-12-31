import Mathlib.Data.List.GetD
import Paper7.OrderForest

/-! # Paper 7, §9.3. Cutting ordered finite emissions into Borel lists

The row of x is its whole ordered list. Its position and the entry maps
are Borel. Positions distinguish all entries, and looking up the row again
at any of its entries returns the same list.
-/

noncomputable section
open Classical Function
namespace Paper7.Ordering
open Pairing Cells

variable {X I : Type*} [MeasurableSpace X] {k : ℕ}

structure Rows (X : Type*) [MeasurableSpace X] (k : ℕ) where
  pos : X → Fin k
  row : X → Fin k → X
  index : BorelChoice pos
  entry : ∀ i, Measurable (fun x => row x i)
  self : ∀ x, row x (pos x) = x
  position : ∀ x i, pos (row x i) = i
  same : ∀ x i, row (row x i) = row x

theorem Rows.injective (L : Rows X k) (x) : Injective (L.row x) :=
  LeftInverse.injective (L.position x)

theorem Rows.disjoint_or_equal (L : Rows X k) {x y : X} {i j : Fin k}
    (h : L.row x i = L.row y j) : L.row x = L.row y := by
  rw [← L.same x i,h,L.same]

/-- One and two positions of an ordered list cost at most six and ten steps. -/
structure Short (R : X → X → Prop) (L : Rows X k) : Prop where
  one : ∀ x i j, i.val + 1 = j.val → Steps R 6 (L.row x i) (L.row x j)
  two : ∀ x i j, i.val + 2 = j.val → Steps R 10 (L.row x i) (L.row x j)

namespace Emission

variable {g : I → X ≃ X}

/-- Enumeration data for the sets that actually occur. -/
structure Listing (E : Emission g) (k : ℕ) where
  order : Pool I → List (List I)
  cover : ∀ x, (order (E.cell x)).toFinset = E.cell x
  unique : ∀ x, (order (E.cell x)).Nodup
  dvd : ∀ x, k ∣ (E.cell x).card
  pos : 0 < k
  inverse : ∀ i, Measurable (g i).symm

namespace Listing
variable {E : Emission g} (A : Listing E k)

def line (x) := A.order (E.cell (E.top x))
def slot (x) := (A.line x).idxOf (E.word x)
def base (x) := k * (A.slot x / k)
def point (x) (i : Fin k) := (A.line x).getD (A.base x + i.val) []
def position (x : X) : Fin k := ⟨A.slot x % k, Nat.mod_lt _ A.pos⟩

theorem valid (x) : A.slot x < (A.line x).length := by
  apply List.idxOf_lt_length_iff.mpr
  have hm := E.here x
  rw [← A.cover] at hm
  exact List.mem_toFinset.mp hm

theorem width (x) : A.base x + k ≤ (A.line x).length := by
  have hd : k ∣ (A.line x).length := by
    rw [line, ← List.toFinset_card_of_nodup (A.unique _), A.cover]
    exact A.dvd _
  have h := A.valid x
  have hq : A.slot x / k < (A.line x).length / k :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_div_cancel' hd])
  have ht := Nat.mul_le_mul_left k hq
  rw [Nat.mul_succ,Nat.mul_div_cancel' hd] at ht
  exact ht

theorem point_eq (x) (i : Fin k) :
    A.point x i = (A.line x)[A.base x + i.val]'(by have := A.width x; omega) :=
  List.getD_eq_getElem _ _ _

theorem point_mem (x) (i : Fin k) : A.point x i ∈ E.cell (E.top x) := by
  rw [← A.cover,A.point_eq]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

theorem point_slot (x) : A.point x (A.position x) = E.word x := by
  rw [point_eq]
  have he : A.base x + (A.position x).val = A.slot x := by
    change k * (A.slot x / k) + A.slot x % k = A.slot x
    exact Nat.div_add_mod _ _
  simp only [he]
  exact List.getElem_idxOf (A.valid x)

theorem recover (x) (i : Fin k) :
    let y := read g (E.top x) (A.point x i)
    E.top y = E.top x ∧ A.position y = i ∧ A.base y = A.base x := by
  let y := read g (E.top x) (A.point x i)
  obtain ⟨ht,hw⟩ := E.unique _ _ (A.point_mem x i)
  have hs : A.slot y = A.base x + i.val := by
    unfold slot line y
    rw [ht,hw,A.point_eq]
    exact (A.unique _).idxOf_getElem _ _
  have hp : A.slot y % k = i.val := by
    rw [hs,base,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  have h := Nat.div_add_mod (A.slot y) k
  refine ⟨ht, Fin.ext hp, ?_⟩
  change A.base y + _ = _ at h
  change A.base y = A.base x
  omega

variable [Fintype I]

theorem line_borel : BorelChoice A.line :=
  ((E.cells.pre E.tops).comp A.order)

theorem slot_borel : BorelChoice A.slot :=
  (A.line_borel.prod E.words).comp fun p => p.1.idxOf p.2

theorem point_borel (i : Fin k) : BorelChoice (fun x => A.point x i) :=
  (A.line_borel.prod A.slot_borel).comp fun p => p.1.getD (k * (p.2 / k) + i.val) []

/-- Cut each emitted list into consecutive full rows. -/
def rows : Rows X k where
  pos := A.position
  row x i := read g (E.top x) (A.point x i)
  index := A.slot_borel.comp (fun n => (⟨n % k,Nat.mod_lt _ A.pos⟩ : Fin k))
  entry i := measurable_switch (A.point_borel i) (fun w x => read g (E.top x) w)
    (fun w => (read_measurable _ A.inverse w).comp E.tops)
  self x := by rw [A.point_slot,E.returns]
  position x i := (A.recover x i).2.1
  same x i := by
    funext j
    obtain ⟨ht,_,hb⟩ := A.recover x i
    unfold point line
    simp only [point,line] at ht hb
    rw [ht,hb]

theorem short {R : X → X → Prop} (hg : ∀ i x, Steps R 1 x (g i x))
    (h : ∀ x, Ordered Child (A.order (E.cell x))) : Short R A.rows := by
  constructor
  · intro x i j he
    change Steps R _ (read g _ (A.point x i)) (read g _ (A.point x j))
    rw [point_eq,point_eq]
    apply read_steps g hg
    have ho : Ordered Child (A.line x) := h _
    simp only [← he,← Nat.add_assoc]
    exact ho.one _ _
  · intro x i j he
    change Steps R _ (read g _ (A.point x i)) (read g _ (A.point x j))
    rw [point_eq,point_eq]
    apply read_steps g hg
    have ho : Ordered Child (A.line x) := h _
    simp only [← he,← Nat.add_assoc]
    exact ho.two _ _

end Listing
end Emission

/-- §§9.2–9.3. No additional regularity of the rank is needed. -/
theorem Forest.lists [Fintype I] (F : Forest I X) {R : X → X → Prop}
    (hg : ∀ i x, Steps R 1 x (F.g i x)) (hk : 2 ≤ k) : ∃ L : Rows X k, Short R L := by
  let D := alternates I k hk
  let E := F.emission D
  let P := fun (S : Pool I) (l : List (List I)) => l.toFinset = S ∧ Ordered Child l
  let order := fun S => if h : ∃ l, P S l then h.choose else []
  have spec (x) : P (E.cell x) (order (E.cell x)) := by
    have h : ∃ l, P (E.cell x) l := F.emitted_order hk x
    unfold order
    rw [dite_eq_left h]
    exact h.choose_spec
  let A : Emission.Listing E k :=
    ⟨order,fun x => (spec x).1,fun x => (spec x).2.unique,
      fun x => done_dvd hk (F.raw D x),by omega,F.back⟩
  exact ⟨A.rows,A.short hg fun x => (spec x).2⟩

end Paper7.Ordering
