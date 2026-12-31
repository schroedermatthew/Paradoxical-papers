import Mathlib.Data.Set.Finite.Lattice
import Paper7.RecurrentLevels

/-! # Paper 7 §§5.3 and 6.1. Reveal times

Deleting a cancelling pair never increases the weighted travel cost.
Every prescribed star at a potential landing is therefore seen before
the new incoming slots are chosen. There are only finitely many choices
of a star location up to a fixed round.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent
variable {n i j : ℕ}

theorem length_lower (n j : ℕ) : j+1 ≤ (plan n j).length := by
  induction j with
  | zero => simp [base]
  | succ j ih =>
    have h : (plan n j).length < (plan n (j+1)).length := length_strict n (Nat.lt_succ_self _)
    omega

theorem weight_append (n : ℕ) (f : Rule → ℕ) (u v : Word) :
    weight n f (u++v) = weight n f u + weight n f v := by
  simp [weight]

theorem weight_reduces (n : ℕ) (f : Rule → ℕ) {u v : Word} (h : FreeGroup.Red u v) :
    weight n f v ≤ weight n f u := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih =>
    apply le_trans _ ih
    cases step
    simp only [weight,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

def lengthAt (n : ℕ) (v : Γ) := weight n Rule.length v.toWord
def reveal (n : ℕ) (v : Γ) (j : ℕ) := lengthAt n v + (plan n j).length

theorem length_mk (n : ℕ) (w : Word) :
    lengthAt n (FreeGroup.mk w) ≤ weight n Rule.length w := by
  rw [lengthAt,FreeGroup.toWord_mk]
  exact weight_reduces n _ FreeGroup.reduce.red

theorem triangle (n : ℕ) (v g : Γ) :
    lengthAt n (v*g) ≤ lengthAt n v + lengthAt n g := by
  simp only [lengthAt,FreeGroup.toWord_mul,← weight_append]
  exact weight_reduces n _ FreeGroup.reduce.red

theorem target_known (v : Γ) {q} (h : q ∈ (plan n j).patch) :
    reveal n (v * FreeGroup.mk q.1) q.2 < reveal n v j := by
  have h₁ := triangle n v (FreeGroup.mk q.1)
  have h₂ := length_mk n q.1
  have h₃ := time_for_star h
  unfold reveal
  omega

theorem light_slots (n t : ℕ) :
    {a : Slot | (plan n (level n a)).length ≤ t}.Finite := by
  apply (((Finset.range (plan n t).start).finite_toSet).prod (finite_univ (α := Bool))).subset
  intro a ha
  have h : (plan n (level n a)).length ≤ t := ha
  have := length_lower n (level n a)
  exact ⟨Finset.mem_range.mpr ((level_lt _ _ _).mp (by omega)),mem_univ _⟩

theorem light_words (n t : ℕ) : {w : Word | weight n Rule.length w ≤ t}.Finite := by
  induction t with
  | zero =>
    apply (finite_singleton ([] : Word)).subset
    intro w h
    cases w with
    | nil => rfl
    | cons a w =>
      have := length_lower n (level n a)
      change weight n Rule.length (a::w) ≤ 0 at h
      simp only [weight,List.map_cons,List.sum_cons] at h
      omega
  | succ t ih =>
    apply ((((light_slots n (t+1)).prod ih).image (fun p => p.1 :: p.2)).insert []).subset
    intro w h
    cases w with
    | nil => exact .inl rfl
    | cons a w =>
      have := length_lower n (level n a)
      change weight n Rule.length (a::w) ≤ t+1 at h
      simp only [weight,List.map_cons,List.sum_cons] at h
      refine .inr ⟨(a,w),⟨?_,?_⟩,rfl⟩
      · change (plan n (level n a)).length ≤ t+1
        omega
      · change weight n Rule.length w ≤ t
        unfold weight
        omega

theorem finite_round (n t : ℕ) : {a : Γ × ℕ | reveal n a.1 a.2 ≤ t}.Finite := by
  apply (((light_words n t).image FreeGroup.mk).prod (Finset.range t).finite_toSet).subset
  rintro ⟨v,j⟩ h
  change lengthAt n v + (plan n j).length ≤ t at h
  have := length_lower n j
  exact ⟨⟨v.toWord,show lengthAt n v ≤ t by omega,FreeGroup.mk_toWord⟩,
    Finset.mem_range.mpr (show j < t by omega)⟩

end Paper7.Recurrent
