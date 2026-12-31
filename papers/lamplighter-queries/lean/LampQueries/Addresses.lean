import LampQueries.Box

/-! # §5. An address records its bit index in a lamp past the box -/
open Finset LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampQueries.Box

def Moves (s : W) := s = t ∨ s = a ∨ s = t*a

def J (N : ℕ) := 4*N+10
def address (N : ℕ) (g : W) (k : ℕ) := g * lampMove (J N) (k+1)

variable {N : ℕ} {s g h : W}

theorem blank (x : Code N) (hs : s = 1 ∨ Moves s) :
    (loc x * s).lamps (J N) = 0 := by
  have b : (loc x).lamps (J N) = 0 := by
    simp only [loc,bulbs_at]
    refine sum_eq_zero fun i _ => ?_
    exact Finsupp.single_eq_of_ne (by unfold J; omega)
  rw [mul_lamps,add_apply,b,zero_add,translate_apply,Nat.cast_one,one_mul]
  have l : 1 < -(loc x).height + (J N:ℤ) := by simp only [loc,J]; omega
  rcases hs with rfl|rfl|rfl|rfl
  · simp
  · simp [t]
  · simp [a,Finsupp.single_eq_of_ne (show -(loc x).height + (J N:ℤ) ≠ 0 by omega)]
  · simp [mul_lamps,t,a,Finsupp.single_eq_of_ne
      (show -(1:ℤ) + (-(loc x).height + (J N:ℤ)) ≠ 0 by omega)]

theorem recorded (k : ℕ) (hs : s = 1 ∨ Moves s) (hg : g ∈ window N s) :
    (address N g k).lamps ((address N g k).height + J N) = (k:ℤ)+1 := by
  have b : g.lamps (g.height + J N) = 0 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    have e (y : W) : (y⁻¹).lamps = -translate ((1:ℕ)*(-y.height)) y.lamps := rfl
    have z (y : W) : (y⁻¹).height = -y.height := rfl
    rw [entry,e,z]
    rw [neg_apply,translate_apply,Nat.cast_one,one_mul,neg_neg,add_neg_cancel_left,
      blank x hs,neg_zero]
  simp [address,mul_lamps,b,lampMove]

theorem distinct (hs : Moves s) {d : ℕ} :
    Function.Injective (fun z : (↥(window N 1 ∪ window N s)) × Fin d =>
      address N z.1.val z.2.val) := by
  intro i j eq
  have id (x : ↥(window N 1 ∪ window N s)) (k : ℕ) :
      (address N x.val k).lamps ((address N x.val k).height + J N) = (k:ℤ)+1 := by
    rcases mem_union.mp x.property with h|h
    · exact recorded k (.inl rfl) h
    exact recorded k (.inr hs) h
  change address N i.1.val i.2.val = address N j.1.val j.2.val at eq
  have a := id i.1 i.2.val
  rw [eq,id j.1 j.2.val] at a
  have b : i.2 = j.2 := Fin.ext (by omega)
  rw [b] at eq
  exact Prod.ext (Subtype.ext (mul_right_cancel eq)) b

theorem address_cost (hg : g ∈ window N 1) (k : ℕ) :
    wordLength (address N g k) ≤ 3*N*N + N + 2*J N + (k+1) :=
  (length_prod _ _).trans (by have := cost hg; have := length_lamp (J N) (k+1); omega)

end LampQueries.Box
