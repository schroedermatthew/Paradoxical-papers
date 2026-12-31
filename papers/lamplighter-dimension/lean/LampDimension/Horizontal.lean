import LampDimension.Bernoulli
import LampDimension.Lists
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

/-! # §§3–4. Horizontal boxes and their orbit neighborhoods
Use the sup norm of the coefficients. It dominates each coordinate
even if different coefficient vectors induce the same point. -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli

def supported (m : ℕ) (g : W) := g.height = 0 ∧
  ∀ j : ℤ, j < -(m:ℤ) ∨ (m:ℤ) < j → g.lamps j = 0

abbrev Band (m : ℕ) := ↥(Icc (-(m:ℤ)) (m:ℤ))

theorem box_finite (m r : ℕ) :
    {g : W | supported m g ∧ ∀ j, |g.lamps j| ≤ r}.Finite := by
  let S := {g : W | supported m g ∧ ∀ j, |g.lamps j| ≤ r}
  let f := fun g : W => fun j : Band m => g.lamps j.val
  have inj : Set.InjOn f S := by
    intro a ha b hb e
    refine Lamp.ext ?_ (ha.1.1.trans hb.1.1.symm)
    ext j
    by_cases p : j ∈ Icc (-(m:ℤ)) m
    · exact congrFun e ⟨j,p⟩
    rw [mem_Icc] at p
    rw [ha.1.2 j (by omega),hb.1.2 j (by omega)]
  have im : (f '' S).Finite := by
    apply (Set.Finite.pi' (fun _ : Band m => Set.finite_Icc (-(r:ℤ)) r)).subset
    rintro _ ⟨g,hg,rfl⟩ i
    exact abs_le.mp (hg.2 i.val)
  exact im.of_finite_image inj

def box (m r : ℕ) : Finset W := (box_finite m r).toFinset

theorem mem_box_iff {m r : ℕ} {g : W} :
    g ∈ box m r ↔ g.height = 0 ∧
      (∀ j : ℤ, j < -(m:ℤ) ∨ (m:ℤ) < j → g.lamps j = 0) ∧
      ∀ j, |g.lamps j| ≤ r := by
  rw [box,Set.Finite.mem_toFinset]
  exact and_assoc

variable {m r s t : ℕ} {X : Type} [MulAction W X] {x y z : X}

theorem one (m r : ℕ) : (1 : W) ∈ box m r := by simp [mem_box_iff]

theorem mono {g : W} (le : r ≤ s) (a : g ∈ box m r) : g ∈ box m s := by
  rw [mem_box_iff] at a ⊢
  exact ⟨a.1,a.2.1,fun j => (a.2.2 j).trans (by omega)⟩

theorem inv {g : W} (a : g ∈ box m r) : g⁻¹ ∈ box m r := by
  rw [mem_box_iff] at a ⊢
  have z : (g⁻¹).lamps = -g.lamps := by
    change -translate ((1:ℤ)*(-g.height)) g.lamps = _
    simp [a.1]
  refine ⟨by change -g.height = 0;rw [a.1,neg_zero],?_,?_⟩
  · intro j hj
    simp [z,a.2.1 j hj]
  intro j
  simpa [z] using a.2.2 j

theorem mul {g h : W} (a : g ∈ box m r) (b : h ∈ box m s) : g*h ∈ box m (r+s) := by
  rw [mem_box_iff] at a b ⊢
  have eq : (g*h).lamps = g.lamps + h.lamps := by simp [mul_lamps,a.1]
  refine ⟨by simp [a.1,b.1],fun j hj => by simp [eq,a.2.1 j hj,b.2.1 j hj],fun j => ?_⟩
  rw [eq,add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (a.2.2 j) (b.2.2 j))

def Near (m r : ℕ) (x y : X) := ∃ g ∈ box m r, g • x = y

theorem stay (m r : ℕ) (x : X) : Near m r x x := ⟨1,one m r,one_smul _ _⟩
theorem back (a : Near m r x y) : Near m r y x := by
  obtain ⟨g,hg,rfl⟩ := a
  exact ⟨_,inv hg,inv_smul_smul _ _⟩
theorem chain (a : Near m r x y) (b : Near m s y z) : Near m (r+s) x z := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨h,hh,rfl⟩ := b
  rw [Nat.add_comm]
  exact ⟨_,mul hh hg,mul_smul _ _ _⟩
theorem widen (le : r ≤ s) (a : Near m r x y) : Near m s x y := by
  obtain ⟨g,hg,rfl⟩ := a
  exact ⟨_,mono le hg,rfl⟩

def thick (m r : ℕ) (A : Set X) := {x | ∃ y ∈ A, Near m r x y}

theorem here {A : Set X} (m r : ℕ) (h : x ∈ A) : x ∈ thick m r A :=
  ⟨x,h,stay m r x⟩

variable [MeasurableSpace X] [MeasurableConstSMul W X]

theorem thick_B (m r : ℕ) {A : Set X} (b : MeasurableSet A) :
    MeasurableSet (thick m r A) := by
  have e : thick m r A = {x | ∃ g ∈ box m r, g • x ∈ A} := by
    ext x
    constructor
    · rintro ⟨y,h,⟨g,hg,rfl⟩⟩
      exact ⟨_,hg,h⟩
    rintro ⟨g,hg,h⟩
    exact ⟨_,h,g,hg,rfl⟩
  rw [e]
  exact (Measurable.exists fun g : W => measurable_const.and
    (b.mem.comp (measurable_const_smul g))).setOf

end LampDimension.Horizontal
