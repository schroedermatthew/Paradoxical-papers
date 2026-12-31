import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Card
import Paper7.RecurrentSchedule

/-! # Paper 7 §5.3. Slot levels and the two numerical scales

The chosen upper bounds use the maximum word length in the template
before reduction. This bounds the reduced distances too. The charge
budget counts distinct vertices, even when there are several words
for the same vertex.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent
variable {n i j : ℕ} {a : Slot}

theorem has_level (n : ℕ) (a : Slot) : ∃ i, a ∈ (plan n i).slots := by
  have bound : a.1+1 ≤ (plan n (a.1+1)).start := (start_strict n).id_le _
  obtain ⟨i,_,h⟩ := covered n _ a bound
  exact ⟨i,h⟩

def level (n : ℕ) (a : Slot) := (has_level n a).choose

theorem slot_mem (n : ℕ) (a : Slot) : a ∈ (plan n (level n a)).slots :=
  (has_level n a).choose_spec

theorem unique_level (ha : a ∈ (plan n i).slots) (hb : a ∈ (plan n j).slots) : i = j := by
  rw [Rule.mem_slots] at ha hb
  rcases lt_trichotomy i j with lt|eq|gt
  · have := bounded n lt; omega
  · exact eq
  · have := bounded n gt; omega

theorem level_eq (ha : a ∈ (plan n i).slots) : level n a = i := unique_level (slot_mem _ _) ha

@[simp] theorem rev_level (n : ℕ) (a : Slot) : level n (rev a) = level n a := by
  apply level_eq
  exact Rule.mem_slots.mpr ((Rule.mem_slots (a := a)).mp (slot_mem n a))

theorem level_lt (n : ℕ) (a : Slot) (j) : level n a < j ↔ a.1 < (plan n j).start := by
  constructor
  · intro h
    exact (Rule.mem_slots.mp (slot_mem n a)).2.trans_le (bounded n h)
  · intro h
    obtain ⟨i,lt,e⟩ := covered n j a h
    rwa [level_eq e]

theorem slot_count (r : Rule) : r.slots.card = 2*r.width := by
  rw [Rule.slots,Finset.card_product,Finset.card_image_of_injective _ (by
    intro i j h
    exact Nat.add_left_cancel h),Finset.card_range,Finset.card_univ,Fintype.card_bool,mul_comm]

def N (n j : ℕ) := (vertices (plan n j).patch).card
def T (n j : ℕ) := cost n (plan n) j (plan n j).patch

theorem target_budget (n j : ℕ) :
    T n j = n+3 + 2*N n j + N n j *
      ∑ i ∈ Finset.range j, (plan n i).slots.card * (plan n i).budget := by
  simp only [T,N,cost,olderSum,charge,slot_count]

theorem target_formula (pos : 0 < j) :
    (plan n j).budget = 3*T n j ∧
    (plan n j).width = denominator n j * T n j + 3 := by
  unfold T
  rw [plan_next _ _ pos]
  exact ⟨rfl,rfl⟩

theorem width_large (pos : 0 < j) :
    4*n*2^j * T n j < (plan n j).width - 2 := by
  rw [(target_formula pos).2,denominator]
  omega

def scale (n j : ℕ) (f : Rule → ℕ) := olderSum (plan n) j f

theorem le_scale (n : ℕ) (f : Rule → ℕ) (h : i < j) :
    f (plan n i) ≤ scale n j f :=
  Finset.single_le_sum (f := fun k => f (plan n k)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr h)

theorem scales (n : ℕ) (pos : 0 < j) :
    (plan n j).length = (depth (plan n j).patch + 1)*scale n j Rule.length + 1 ∧
    (plan n j).height = (depth (plan n j).patch + 1)*scale n j Rule.height + 2 := by
  rw [plan_next _ _ pos]
  exact ⟨rfl,rfl⟩

theorem length_strict (n : ℕ) : StrictMono (fun i => (plan n i).length) := by
  intro i j lt
  change (plan n i).length < (plan n j).length
  rw [(scales n (by omega : 0 < j)).1,Nat.add_mul,one_mul]
  have := le_scale n Rule.length lt
  omega

theorem height_strict (n : ℕ) : StrictMono (fun i => (plan n i).height) := by
  intro i j lt
  change (plan n i).height < (plan n j).height
  rw [(scales n (by omega : 0 < j)).2,Nat.add_mul,one_mul]
  have := le_scale n Rule.height lt
  omega

def weight (n : ℕ) (f : Rule → ℕ) (w : Word) :=
  (w.map (fun a => f (plan n (level n a)))).sum

theorem weight_bound {w : Word} (f : Rule → ℕ) (h : Before (plan n j).start w) :
    weight n f w ≤ w.length * scale n j f := by
  induction w with
  | nil => simp [weight]
  | cons a w ih =>
    have e := le_scale n f ((level_lt n a j).mpr (h a (by simp)))
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_mul,one_mul] at ht ⊢
    omega

theorem level_bound {q} (h : q ∈ (plan n j).patch) (f : Rule → ℕ) :
    weight n f q.1 ≤ depth (plan n j).patch * scale n j f := by
  apply (weight_bound f (older n j q h).2).trans
  exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun u : Word × ℕ => u.1.length) h)

theorem time_for_star {q} (h : q ∈ (plan n j).patch) :
    weight n Rule.length q.1 + (plan n q.2).length < (plan n j).length := by
  have lt := (older n j q h).1
  have cost := level_bound h Rule.length
  have le := le_scale n Rule.length lt
  rw [(scales n (by omega : 0 < j)).1,Nat.add_mul,one_mul]
  omega

theorem height_for_star {q} (h : q ∈ (plan n j).patch) (lt : i < j) :
    weight n Rule.height q.1 + 2 + (plan n i).height ≤ (plan n j).height := by
  have cost := level_bound h Rule.height
  have le := le_scale n Rule.height lt
  rw [(scales n (by omega : 0 < j)).2,Nat.add_mul,one_mul]
  omega

end Paper7.Recurrent
