import Paper8.ExampleCounting
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

/-! §§11.2–11.3. Each output coordinate forgets its own digit. Instead
of indexing inputs by distinct read sites, index by all the possible
descriptions of those sites, allowing duplicate descriptions. -/

open Finset
open scoped Classical
namespace Paper8.Digits

abbrev Other {d : ℕ} (j : Fin d) := {i : Fin d // i ≠ j}

abbrev Input (D : Type) (d m : ℕ) := D × (Σ j : Fin d, Other j → Fin m)

variable {d m : ℕ} {D : Type}

def key (a : D) (t : Fin d → Fin m) (j : Fin d) : Input D d m :=
  (a,⟨j,fun i => t i.val⟩)

theorem card_input [Fintype D] : Fintype.card (Input D d m) =
    (Fintype.card D * d) * m^(d-1) := by
  have hk (j : Fin d) : Fintype.card (Other j) = d-1 := by
    change Fintype.card {i : Fin d // ¬ i = j} = _
    rw [Fintype.card_subtype_compl (fun i => i = j),Fintype.card_subtype_eq,Fintype.card_fin]
  simp only [Input,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fun,hk,
    Fintype.card_fin,sum_const,card_univ,smul_eq_mul,mul_assoc]

/-- A common radix works for any family of correction rules. Each trial
has one independently selectable lamp at each output site and each
boundary correction. -/
theorem choices (D E B : Type) [Fintype D] [Fintype E] [Fintype B] [Nonempty B] (d : ℕ) :
    ∃ m : ℕ, 1 < m ∧ ∀ choose : D → Fin d → E → B,
      ∃ lamps : (Fin d → Fin m) → D → Fin d → B,
        ∀ input : Input D d m → E, ∃ t : Fin d → Fin m,
          ∀ a j, lamps t a j = choose a j (input (key a t j)) := by
  let b := Fintype.card (D → Fin d → B)
  let e := Fintype.card E
  let k := Fintype.card D * d
  obtain ⟨m,hm,h⟩ := radix (e^k) b Fintype.card_pos
  refine ⟨m,hm,fun choose => ?_⟩
  let hit (f : Input D d m → E) (t : Fin d → Fin m) (a : D) (j : Fin d) :=
    choose a j (f (key a t j))
  have bound : e^(k * m^(d-1)) * (b-1)^(m^d) < b^(m^d) := by
    by_cases h0 : d = 0
    · have hk : k = 0 := by simp [k,h0]
      have hb : 0 < b := Fintype.card_pos
      rw [hk,zero_mul,pow_zero,one_mul,h0,pow_zero,pow_one,pow_one]
      omega
    have he : m ^ d = m * m^(d-1) := by
      conv_lhs => rw [show d = d-1+1 by omega,pow_succ']
    rw [he,pow_mul e k,pow_mul (b-1) m,pow_mul b m,← mul_pow]
    exact Nat.pow_lt_pow_left h (Nat.pow_pos (show 0 < m by omega)).ne'
  obtain ⟨lamps,hits⟩ := select hit (by
    have ha : Fintype.card (Fin d → Fin m) = m^d := by simp
    rw [ha,Fintype.card_fun,card_input]
    exact bound)
  refine ⟨lamps,fun input => ?_⟩
  obtain ⟨t,ht⟩ := hits input
  exact ⟨t,fun a j => congrFun (congrFun ht a) j⟩

section Sites
variable {I : Type} [AddCommGroup I]

def offset (b : D → Fin d → I) (a : D) (t : Fin d → Fin m) : I :=
  ∑ i, ((t i).val * m^i.val) • b a i

def read (c b : D → Fin d → I) (p : Input D d m) : I :=
  c p.1 p.2.1 + ∑ i : Fin d, if h : i ≠ p.2.1 then
    ((p.2.2 ⟨i,h⟩).val * m^i.val) • (b p.1 p.2.1 - b p.1 i) else 0

/-- Equation (10). The term involving digit j cancels at site j. -/
theorem read_eq (c b : D → Fin d → I) (a : D) (t : Fin d → Fin m) (j : Fin d) :
    read c b (key a t j) = c a j + (code t) • b a j - offset b a t := by
  unfold code offset
  rw [Finset.sum_smul,add_sub_assoc,← Finset.sum_sub_distrib]
  refine congrArg (c a j + ·) (sum_congr rfl fun i _ => ?_)
  simp only [key,smul_sub]
  by_cases h : i ≠ j
  · simp [h]
  · simp [not_ne_iff.mp h]

end Sites
end Paper8.Digits
