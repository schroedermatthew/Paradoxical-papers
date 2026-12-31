import LampDimension.Partitions
import LampDimension.Tape

/-! # §5. Bounds for arbitrary covers on a free orbit -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

variable {X ι : Type} [MulAction W X] {s : ℕ} {D : ℝ}

/-- A family is the restriction of a partition to its domain. Outside
the domain one can always use singleton classes. -/
structure Cover (s : ℕ) (D : ℝ) (X ι : Type) [MulAction W X] where
  A : ι → Set X
  R : ι → Setoid X
  full : ∀ x, ∃ i, x ∈ A i
  sep : ∀ i, Separated s (A i) (R i)
  bound : ∀ i, BoundedCell D (R i)

namespace Cover

/-- In particular, there is no requirement on points outside a domain:
a relation satisfying the diameter bound only on the domain suffices. -/
def restrict (A : ι → Set X) (R : ι → Setoid X) (full : ∀ x, ∃ i, x ∈ A i)
    (sep : ∀ i, Separated s (A i) (R i))
    (diam : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, (R i).r x y →
      ∃ g, short ⌊D⌋₊ g ∧ g • x = y) : Cover s D X ι where
  A := A
  R i := {
    r := fun x y => x = y ∨ x ∈ A i ∧ y ∈ A i ∧ (R i).r x y
    iseqv := by
      refine ⟨fun _ => .inl rfl,?_,?_⟩
      · rintro x y (a|⟨u,v,h⟩)
        · exact .inl a.symm
        exact .inr ⟨v,u,(R i).symm h⟩
      · rintro x y z (rfl|⟨u,v,h⟩) b
        · exact b
        rcases b with rfl|⟨_,w,k⟩
        · exact .inr ⟨u,v,h⟩
        exact .inr ⟨u,w,(R i).trans h k⟩ }
  full := full
  sep i x hx g hg hy := .inr ⟨hx,hy,sep i x hx g hg hy⟩
  bound := by
    rintro i x y (rfl|⟨u,v,h⟩)
    · exact ⟨1,short_one _,one_smul _ _⟩
    exact diam i x u y v h

def orbit (c : Cover s D X ι) (o : X) (free : ∀ g : W, g • o = o → g = 1) :
    Cover s D W ι where
  A i := {x : W | x • o ∈ c.A i}
  R i := (c.R i).comap (fun g : W => g • o)
  full x := c.full (x • o)
  sep i x hx g hg hy := by
    change (c.R i).r (x • o) ((g*x) • o)
    rw [mul_smul]
    exact c.sep i _ hx g hg (by rw [← mul_smul]; exact hy)
  bound i x y h := by
    obtain ⟨g,hg,e⟩ := c.bound i (x • o) (y • o) h
    have a : y⁻¹*(g*x) = 1 := free _ (by rw [mul_smul,mul_smul,e,inv_smul_smul])
    exact ⟨g,hg,(inv_mul_eq_one.mp a).symm⟩

variable (c : Cover s D W ι)

def center (i : ι) (x : W) := rep c.R i x

theorem displacement (i : ι) (x : W) :
    short ⌊D⌋₊ (x*(c.center i x)⁻¹) := by
  obtain ⟨g,hg,e⟩ := c.bound i (c.center i x) x
    (Quotient.exact (Quotient.out_eq (Quotient.mk (c.R i) x)))
  change g * c.center i x = x at e
  have eq : x*(c.center i x)⁻¹ = g := by
    conv_lhs => lhs; rw [← e]
    exact mul_inv_cancel_right _ _
  rwa [eq]

theorem joint {i : ι} {x y : W} (hx : x ∈ c.A i) (hy : y ∈ c.A i)
    (near : short s (y*x⁻¹)) : c.center i x = c.center i y := by
  have e : (y*x⁻¹) • x = y := by change y*x⁻¹*x = y; simp
  have r := c.sep i x hx _ near (e.symm ▸ hy)
  rw [e] at r
  exact congrArg Quotient.out (Quotient.sound r)

end Cover

/-- A letter shifts the old lamps or increments one lamp. -/
theorem word_window {g : W} (h : short s g) (j : ℤ) :
    |g.lamps j| ≤ (s:ℤ) ∧ ((j < -(s:ℤ) ∨ (s:ℤ) < j) → g.lamps j = 0) := by
  obtain ⟨w,l,ok,rfl⟩ := h
  induction w generalizing s j with
  | nil => simp
  | cons x w ih =>
    have letter := ok x (by simp)
    have hx : -1 ≤ x.height ∧ x.height ≤ 1 := by
      rcases letter with rfl|rfl|rfl|rfl <;> decide
    have sub := ih (s := w.length) (-x.height+j) le_rfl
      (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    have hd : |x.lamps j| ≤ 1 ∧ (j ≠ 0 → x.lamps j = 0) := by
      have inv (u : W) : (u⁻¹).lamps = -translate ((1:ℕ)*(-u.height)) u.lamps := rfl
      rcases letter with rfl|rfl|rfl|rfl <;>
        by_cases e : j = 0 <;> simp [a,T,inv,e]
    rw [List.length_cons] at l
    simp only [List.prod_cons,mul_lamps,add_apply,translate_apply,Nat.cast_one,one_mul]
    constructor
    · apply (abs_add_le _ _).trans
      omega
    intro outside
    rw [hd.2 (by omega),sub.2 (by omega),add_zero]

end LampDimension
