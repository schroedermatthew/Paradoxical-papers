import LampDimension.Tour
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! §3. Count descriptions, retaining multiplicity at nonfree points. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}

abbrev Axis (m : ℕ) := Fin (2*m+1)
abbrev Bin (m : ℕ) := Option (Axis m × Bool)
abbrev Bag (m : ℕ) := Bin m →₀ ℕ
abbrev Frame (m : ℕ) := ℤ × Bag m

def desc (m h r : ℕ) : Finset (Frame m) :=
  Icc (-(h:ℤ)) h ×ˢ univ.finsuppAntidiag r

theorem mem_desc {j : ℤ} {f : Bag m} :
    (j,f) ∈ desc m h r ↔ (-(h:ℤ) ≤ j ∧ j ≤ h) ∧ ∑ i, f i = r := by
  simp [desc,mem_finsuppAntidiag]

def dim (m : ℕ) := (2*m+1)*2

theorem desc_card (m h r : ℕ) :
    (desc m h r).card = (2*h+1)*(dim m+r).choose (dim m) := by
  have d : (Icc (-(h:ℤ)) h).card = 2*h+1 := by rw [Int.card_Icc]; omega
  rw [desc,card_product,d,card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_option,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,dim,show (2*m+1)*2+1+r-1 =
      (2*m+1)*2+r by omega,Nat.choose_symm_add]

def address (i : Axis m) := -(m:ℤ)+i.val
def diff (f : Bag m) (i : Axis m) : ℤ :=
  (f (some (i,true)):ℤ) - f (some (i,false))

def edits (f : Bag m) : W :=
  ⟨∑ i, Finsupp.single (address i) (diff f i),0⟩

def act (j : Frame m) : W := edits j.2 * T j.1

theorem coeff (f : Bag m) (i : Axis m) :
    (edits f).lamps (address i) = diff f i := by
  simp only [edits,sum_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Finsupp.single_apply,address]
    exact fun h => (ne (Fin.ext h.symm)).elim
  simp

theorem zero_coeff (f : Bag m) (j : ℤ) (out : j < -(m:ℤ) ∨ (m:ℤ) < j) :
    (edits f).lamps j = 0 := by
  simp only [edits,sum_apply]
  apply sum_eq_zero
  intro i _
  rw [Finsupp.single_apply,ite_eq_right]
  unfold address; omega

theorem edits_short {f : Bag m} (e : ∑ i, f i = r) : short (r+4*m) (edits f) := by
  apply short_mono (tour _ rfl (zero_coeff f))
  apply Nat.add_le_add_right
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.sum_option,Fintype.sum_prod_type] at e
  apply le_trans _ ((Nat.le_add_left _ _).trans e.le)
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_bool,show -(m:ℤ)+i.val = address i from rfl,coeff,diff]
  omega

theorem act_short {j : Frame m} (e : j ∈ desc m h r) :
    short (r+4*m+h) (act j) := by
  obtain ⟨⟨l,u⟩,d⟩ := mem_desc.mp e
  exact short_mul (edits_short d) (short_T l u)

end LampDimension.Routes
