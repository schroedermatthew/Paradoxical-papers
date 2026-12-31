import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fintype.Card

/-! §4. Signed charges can be routed along a connected graph of permitted
pairs of cells. This proof moves each vertex demand along a finite path
to a common source. It works in every abelian group. -/

noncomputable section
open Classical
namespace Paper2.Transport
variable {X Y Q : Type*} [Fintype X] [Fintype Y] [AddCommGroup Q]
  {E : X → Y → Prop}

def Feasible (E : X → Y → Prop) (a : X → Q) (b : Y → Q) : Prop :=
  ∃ f : X → Y → Q, (∀ x y, ¬E x y → f x y = 0) ∧
    (∀ x, ∑ y, f x y = a x) ∧ (∀ y, ∑ x, f x y = b y)

def pulse {J : Type*} (j : J) (q : Q) (i : J) := if i = j then q else 0

theorem send {x : X} {y : Y} (h : E x y) (q : Q) :
    Feasible E (pulse x q) (pulse y q) := by
  refine ⟨fun a b => if a = x then pulse y q b else 0,?_,?_,?_⟩
  · rintro a b hn
    by_cases ha : a = x
    · subst a
      have hb : b ≠ y := by rintro rfl; contradiction
      simp [pulse,hb]
    · simp [ha]
  · intro a
    by_cases ha : a = x <;> simp [pulse,ha]
  · intro
    simp

theorem Feasible.add {a c : X → Q} {b d : Y → Q}
    (h : Feasible E a b) (g : Feasible E c d) : Feasible E (a+c) (b+d) := by
  obtain ⟨f,hf,hx,hy⟩ := h
  obtain ⟨u,hu,hu₁,hu₂⟩ := g
  exact ⟨f+u,fun x y hn => by simp [hf _ _ hn,hu _ _ hn],
    fun x => by simp [Finset.sum_add_distrib,hx,hu₁],
    fun y => by simp [Finset.sum_add_distrib,hy,hu₂]⟩

theorem Feasible.neg {a : X → Q} {b : Y → Q}
    (h : Feasible E a b) : Feasible E (-a) (-b) := by
  obtain ⟨f,hf,hx,hy⟩ := h
  exact ⟨-f,fun x y hn => by simp [hf _ _ hn], fun x => by simp [hx],fun y => by simp [hy]⟩

theorem combine {J : Type*} [Fintype J] {a : J → X → Q} {b : J → Y → Q}
    (h : ∀ j, Feasible E (a j) (b j)) :
    Feasible E (∑ j, a j) (∑ j, b j) := by
  choose f hf hx hy using h
  refine ⟨∑ j, f j,?_,?_,?_⟩
  · intro x y hn
    simp [Finset.sum_apply, fun j => hf j x y hn]
  · intro x
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [hx]
  · intro y
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [hy]

def Joined (E : X → Y → Prop) :=
  Relation.ReflTransGen fun x z => ∃ y, E x y ∧ E z y

theorem move {x z : X} (h : Joined E x z) (q : Q) :
    Feasible E (pulse x q - pulse z q) 0 := by
  induction h with
  | refl =>
    rw [sub_self]
    exact ⟨0,by simp⟩
  | tail _ h ih =>
    obtain ⟨y,hy,hy'⟩ := h
    have ht := ih.add ((send hy q).add (send hy' q).neg)
    simpa [← sub_eq_add_neg] using ht

theorem route (x₀ : X) (hc : ∀ x, Joined E x x₀) (hy : ∀ y, ∃ x, E x y)
    (a : X → Q) (b : Y → Q) (he : ∑ x, a x = ∑ y, b y) : Feasible E a b := by
  choose r hr using hy
  have hb (y : Y) : Feasible E (pulse x₀ (b y)) (pulse y (b y)) := by
    have h := (send (hr y) (b y)).add (move (hc (r y)) (b y)).neg
    simpa using h
  have ha := combine (fun x => move (hc x) (a x))
  have h := ha.add (combine hb)
  have e : (∑ x, pulse x₀ (a x)) = ∑ y, pulse x₀ (b y) := by
    ext i
    by_cases hi : i = x₀ <;> simp [pulse, Finset.sum_apply,hi,he]
  rw [Finset.sum_sub_distrib,e,sub_add_cancel,Finset.sum_const_zero,zero_add] at h
  have ha' : (∑ x, pulse x (a x)) = a := by ext; simp [pulse,Finset.sum_apply]
  have hb' : (∑ y, pulse y (b y)) = b := by ext; simp [pulse,Finset.sum_apply]
  rwa [ha',hb'] at h

omit [Fintype X] in
/-- At most s missing coarse partners at each source is enough for a
common permitted target as soon as there are more than 2s target cells. -/
theorem common {s : ℕ} (p : Fin (2*s+1) → Y)
    (h : ∀ x, (Finset.univ.filter fun j => ¬ E x (p j)).card ≤ s)
    (x z : X) : Joined E x z := by
  apply Relation.ReflTransGen.single
  by_contra! hn
  let bad := fun x => Finset.univ.filter fun j => ¬ E x (p j)
  have hall : Finset.univ ⊆ bad x ∪ bad z := by
    intro j _
    by_cases hx : E x (p j)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn _ hx⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
  have hle := (Finset.card_le_card hall).trans
    ((Finset.card_union_le _ _).trans (add_le_add (h x) (h z)))
  rw [Finset.card_univ,Fintype.card_fin] at hle
  omega

end Paper2.Transport
