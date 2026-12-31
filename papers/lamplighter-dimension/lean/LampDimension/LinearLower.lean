import LampDimension.Families
import LampDimension.Simplex

/-! # §5.1. At least ⌈s/3⌉+1 families on a free orbit -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Cube
open Bernoulli

variable {s n : ℕ} {x y : V} {D : ℝ} {ι : Type}

def place (n : ℕ) (x : V) := tape n fun i => x i

theorem along (a : Link n x y) (small : 3*n ≤ s+2) :
    short s (place n y * (place n x)⁻¹) := by
  let d := fun i => (y i:ℤ)-x i
  have e : place n y * (place n x)⁻¹ = tape n d := by
    obtain ⟨h,w⟩ := equal_height (x := place n x) (y := place n y)
      (by simp [place,tape_height])
    apply Lamp.ext
    · rw [w]
      ext j
      simp only [place,sub_apply,tape_at]
      split <;> simp [d]
    exact h.trans (tape_height _ _).symm
  rw [e]
  apply short_mono (tape_cost (m := 1) n d ?_) (by omega)
  intro i hi
  have h := a i hi
  unfold d
  rw [abs_le]
  omega

/-- Normalize a representative by its own height. -/
def read (y : W) (i : ℕ) := y.lamps (y.height+i)

theorem nearby (c : Cover s D W ι) (x : V) (j : ι) (i : ℕ) (hi : i < n) :
    |(x i:ℤ) - read (c.center j (place n x)) i| ≤ (⌊D⌋₊:ℤ) := by
  have a := (word_window (c.displacement j (place n x)) i).1
  have inv (y : W) : (y⁻¹).lamps = -translate ((1:ℕ)*(-y.height)) y.lamps := rfl
  simpa [read,mul_lamps,inv,place,tape_height,tape_at,hi,sub_eq_add_neg] using a

/-- Use the largest index of a near-bottom coordinate, with zero
reserved for representatives having none. -/
def label (n b : ℕ) (y : W) := (range n).sup fun i => if read y i ≤ b then i+1 else 0

theorem marked (c : Cover s D W ι) (n : ℕ) (j : V → ι) :
    Marking (2*⌊D⌋₊+1) n (fun x => label n ⌊D⌋₊ (c.center (j x) (place n x))) := by
  constructor
  · intro x
    refine Finset.sup_le fun i hi => ?_
    have a := mem_range.mp hi
    split <;> omega
  · intro i hi x low
    have b := abs_le.mp (nearby c x (j x) i hi)
    have le := le_sup (s := range n)
      (f := fun k => if read (c.center (j x) (place n x)) k ≤ ⌊D⌋₊ then k+1 else 0)
      (mem_range.mpr hi)
    rw [ite_eq_left (by omega)] at le
    unfold label
    omega
  · intro i hi x high eq
    have b := abs_le.mp (nearby c x (j x) i hi)
    let f := fun k => if read (c.center (j x) (place n x)) k ≤ ⌊D⌋₊ then k+1 else 0
    obtain ⟨k,_,e⟩ := exists_mem_eq_sup (range n) ⟨i,mem_range.mpr hi⟩ f
    have h : f k = i+1 := e.symm.trans eq
    unfold f at h
    split at h
    · have : k = i := by omega
      subst k
      omega
    omega

theorem count [Fintype ι] (c : Cover s D W ι) (n : ℕ) (small : 3*n ≤ s+2) :
    n+1 ≤ Fintype.card ι := by
  choose j hj using fun x => c.full (place n x)
  let col := fun x => label n ⌊D⌋₊ (c.center (j x) (place n x))
  have same (x y) (h : Link n x y) (e : j x = j y) : col x = col y := by
    have hy := hj y
    rw [← e] at hy
    unfold col
    rw [← e,c.joint (hj x) hy (along h small)]
  obtain ⟨f,full,near⟩ := sperner (marked c n j)
  have inj : Function.Injective (fun i => j (f i)) := by
    intro i k e
    have b : col (f i) = col (f k) :=
      (near i k).elim (fun h => same _ _ h e) (fun h => (same _ _ h e.symm).symm)
    exact Fin.ext ((full i).symm.trans (b.trans (full k)))
  simpa using Fintype.card_le_of_injective _ inj

end LampDimension.Cube

namespace LampDimension
open Bernoulli

/-- Theorem B, the exact family lower bound. In fact a single free
orbit suffices. No regularity or uniformity in s is required. -/
theorem theoremB_count {s : ℕ} {D : ℝ} {X ι : Type} [MulAction W X] [Fintype ι]
    (o : X) (free : ∀ g : W, g • o = o → g = 1) (c : Cover s D X ι) :
    (s+2)/3+1 ≤ Fintype.card ι :=
  Cube.count (c.orbit o free) _ (by omega)

end LampDimension
