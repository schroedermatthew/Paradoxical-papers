import LampDimension.Diameter

/-! # §§4–5. Protecting balls on general actions, covers and the free-orbit bound -/

open Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

variable {X ι : Type} [MulAction W X] [Fintype ι]
    {s : ℕ} {D ε : ℝ}

def Holds (s : ℕ) (R : Setoid X) (x : X) :=
  ∀ g, short s g → R.r x (g • x)

def BoundedCell (D : ℝ) (R : Setoid X) :=
  ∀ x y, R.r x y → ∃ g : W, short ⌊D⌋₊ g ∧ g • x = y

/-- Theorem C. No measurable structure on X or bound on the list size. -/
theorem theoremC [Nonempty X] [Nonempty ι] (freeAct : ∀ x : X, ∀ g : W, g • x = x → g = 1)
    (pos : 0 < ε) (half : ε ≤ 1/2) (d : 0 ≤ D)
    (R : ι → Setoid X) (bound : ∀ i, BoundedCell D (R i))
    (success : ∀ x, (1-ε)*Fintype.card ι ≤ number (fun i => Holds s (R i) x)) :
    (1/576:ℝ)*((s:ℝ)/ε)^2 ≤ D := by
  let o := Classical.arbitrary X
  let Q := fun i => (R i).comap (fun g : W => g • o)
  suffices h : Protected s ⌊D⌋₊ ε Q from (h.quadratic pos half).trans (Nat.floor_le d)
  constructor
  · intro i x y h
    obtain ⟨g,shortg,eq⟩ := bound i _ _ h
    have e : y⁻¹*(g*x) = 1 := freeAct o _ (by rw [mul_smul,mul_smul,eq,inv_smul_smul])
    have a : y = g*x := (inv_mul_eq_one.mp e)
    rw [a,mul_inv_cancel_right]
    exact shortg
  · intro x
    apply (success (x • o)).trans
    apply number_mono
    intro i hi g hg
    change (R i).r (x • o) ((g*x) • o)
    rw [mul_smul]
    exact hi g hg

/-- A partial family consists of the classes of R restricted to the
Borel domain A. Separation tests only points retained in that domain. -/
def Separated (s : ℕ) (A : Set X) (R : Setoid X) :=
  ∀ x ∈ A, ∀ g, short s g → g • x ∈ A → R.r x (g • x)

variable [MeasurableSpace X] [MeasurableConstSMul W X]

/-- Theorem B's passage from a successful partition list to a Borel cover.
Each output family inherits the same diameter. -/
theorem cover_of_list [Nonempty ι] (e : ε < 1)
    (R : ι → Setoid X) (rel : ∀ i, Measurable fun z : X × X => (R i).r z.1 z.2)
    (bound : ∀ i, BoundedCell D (R i))
    (success : ∀ x, (1-ε)*Fintype.card ι ≤ number (fun i => Holds s (R i) x)) :
    ∃ A : ι → Set X, (∀ x, ∃ i, x ∈ A i) ∧
      ∀ i, MeasurableSet (A i) ∧ Separated s (A i) (R i) ∧ BoundedCell D (R i) := by
  refine ⟨fun i => {x | Holds s (R i) x},?_,?_⟩
  · intro x
    have p : 0 < number (fun i => Holds s (R i) x) :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr e) (by exact_mod_cast Fintype.card_pos)) (success x)
    unfold number at p
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp p)
    exact ⟨i,(mem_filter.mp hi).2⟩
  intro i
  refine ⟨?_,fun _ hx g hg _ => hx g hg,bound i⟩
  exact (Measurable.forall fun g => measurable_const.imp
    ((rel i).comp (measurable_id.prodMk (measurable_const_smul g)))).setOf

end LampDimension
