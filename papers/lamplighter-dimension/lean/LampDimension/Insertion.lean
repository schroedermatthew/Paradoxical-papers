import LampDimension.Descriptions

/-! §3. Appending a letter to a description costs exactly one slot.
A height change or a missing letter consumes slack. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}

def pick (m : ℕ) (j : ℤ) : Axis m :=
  ⟨min (j+m).toNat (2*m),by omega⟩

theorem pick_eq {j : ℤ} (lo : -(m:ℤ) ≤ j) (hi : j ≤ m) : address (pick m j) = j := by
  unfold address pick; dsimp only; omega

theorem no_edit (f : Bag m) :
    edits (f + Finsupp.single none 1) = edits f := by
  unfold edits
  congr 1
  apply sum_congr rfl
  intro i _
  simp [diff]

theorem insert (f : Bag m) (i : Axis m) (b : Bool) :
    edits (f + Finsupp.single (some (i,b)) 1) =
      edits f * (⟨Finsupp.single (address i) (if b then 1 else -1),0⟩ : W) := by
  have eq (k : Axis m) :
      Finsupp.single (address k) (diff (f + Finsupp.single (some (i,b)) 1) k) =
      Finsupp.single (address k) (diff f k) +
        if k = i then Finsupp.single (address i) (if b then (1:ℤ) else -1) else 0 := by
    by_cases e : k = i
    · subst k
      rw [ite_eq_left rfl,← Finsupp.single_add]
      cases b <;> simp [diff] <;> abel
    simp [diff,e]
  apply Lamp.ext
  · rw [mul_lamps]
    simp only [edits,eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    simp
  simp [edits]

theorem conjug (f : Bag m) (i : Axis m) (b : Bool) :
    edits (f + Finsupp.single (some (i,b)) 1) * T (address i) =
      edits f * T (address i) * (if b then a else a⁻¹) := by
  have eq : (if b then a else a⁻¹) = digit (if b then 1 else -1) := by
    cases b
    · exact inv_eq_of_mul_eq_one_right (by
        apply Lamp.ext <;> simp [digit,a,mul_lamps])
    · rfl
  rw [insert,eq,mul_assoc,mul_assoc]
  congr 1
  apply Lamp.ext
  · ext j
    simp [digit,T,mul_lamps,translate_apply,Finsupp.single_apply,neg_add_eq_zero]
    split_ifs <;> first | rfl | omega
  simp [digit,T]

end LampDimension.Routes
