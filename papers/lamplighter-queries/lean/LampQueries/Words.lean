import LampQueries.Radius
import LampSpeed.PhaseGroup

/-! # §§1 and 3. Concrete word witnesses for the lamp cost -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampQueries

abbrev W := Lamp 1

def a : W := ⟨Finsupp.single 0 1,0⟩
def t : W := ⟨0,1⟩
def letters (u : W) := u = a ∨ u = a⁻¹ ∨ u = t ∨ u = t⁻¹

def lampMove (j r : ℕ) : W := ⟨Finsupp.single j r,0⟩

theorem lamp_add (j r : ℕ) (v : W) : ⇑(lampMove j r * v).lamps = addLamp j r v.lamps := by
  funext k
  by_cases e : k = j
  · subst k
    simp [mul_lamps,lampMove,addLamp,add_comm]
  · simp [mul_lamps,lampMove,addLamp,e,Finsupp.single_eq_of_ne e]

theorem letter_cost (u : W) (h : letters u) (d : ℤ) (n : ℕ) :
    ∑ j ∈ range n, (↑|u.lamps (d+j)| : ℝ) ≤ 1 := by
  have point (j : ℕ) : (↑|u.lamps (d+j)| : ℝ) ≤ if d+(j:ℤ) = 0 then (1:ℝ) else 0 := by
    have inv (g : W) : (g⁻¹).lamps = -translate ((1:ℕ)*(-g.height)) g.lamps := rfl
    rcases h with rfl|rfl|rfl|rfl <;>
      by_cases k : d + (j:ℤ) = 0 <;>
        simp [a,t,inv,Finsupp.single_eq_of_ne,k]
  refine (sum_le_sum (fun j _ => point j)).trans ?_
  by_cases h : ∃ j ∈ range n, d + (j : ℤ) = 0
  · obtain ⟨j,hj,e⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · simp [e]
    · intro k _ ne
      exact ite_eq_right (by omega)
  · push Not at h
    rw [sum_eq_zero (fun j hj => ite_eq_right (h j hj))]
    norm_num

/-- A letter contributes at most one unit to the sum over any translated
window. This includes words using negative lamp values and inverse moves. -/
theorem word_cost (l : List W) (h : ∀ u ∈ l, letters u) (d : ℤ) (n : ℕ) :
    ∑ j ∈ range n, (↑|l.prod.lamps (d+j)| : ℝ) ≤ l.length := by
  induction l generalizing d with
  | nil => simp
  | cons u l ih =>
    have a := letter_cost u (h u (by simp)) d n
    have b := ih (fun v hv => h v (by simp [hv])) (-u.height + d)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,mul_lamps]
    rw [add_comm (l.length : ℝ) 1]
    apply le_trans _ (add_le_add a b)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    simp only [add_apply,translate_apply,Nat.cast_one,one_mul,add_assoc]
    exact_mod_cast abs_add_le (u.lamps (d+j)) (l.prod.lamps (-u.height + (d+j)))

def HasLength (v : W) (l : ℕ) :=
  ∃ w : List W, w.length = l ∧ (∀ u ∈ w, letters u) ∧ w.prod = v

theorem cost_of_word {v : W} {l : ℕ} (h : HasLength v l) (n : ℕ) :
    ∑ j ∈ range n, (↑|v.lamps j|:ℝ) ≤ l := by
  obtain ⟨w,rfl,hw,rfl⟩ := h
  simpa using word_cost w hw 0 n

end LampQueries
