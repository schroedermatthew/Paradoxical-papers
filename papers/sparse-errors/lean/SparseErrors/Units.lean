import SparseErrors.Theorems
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.CardEmbedding

/-! # §4.3. Integral units on finitely many moves -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Units

abbrev Ticket (L : Finset G) (q : ℕ) := ↥L × Fin (2*q)

def list (L : Finset G) (q : ℕ) (f : G → ℝ) : Finset (Ticket L q) :=
  Finset.univ.filter (fun z => ((z.2.val+1 : ℕ) : ℝ) ≤ ((2*q : ℕ) : ℝ) * f z.1.val)

omit [Group G] in
theorem count (L : Finset G) (q : ℕ) (f : G → ℝ)
    (nonneg : ∀ g ∈ L, 0 ≤ f g) (high : ∀ g ∈ L, f g ≤ 1) :
    (list L q f).card = ∑ g ∈ L, ⌊((2*q : ℕ) : ℝ) * f g⌋₊ := by
  rw [← Finset.sum_coe_sort, list, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.card_filter,← Finset.card_range ⌊((2*q : ℕ) : ℝ) * f g.val⌋₊]
  have ge := mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*q)) (nonneg g.val g.prop)
  have cap := Nat.floor_le_of_le (mul_le_of_le_one_right
    (Nat.cast_nonneg (α := ℝ) (2*q)) (high g.val g.prop))
  refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
  · intro i hi
    exact Finset.mem_range.mpr (Nat.le_floor (Finset.mem_filter.mp hi).2)
  intro i hi
  have h := Finset.mem_range.mp hi
  exact ⟨⟨i,h.trans_le cap⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Nat.cast_le.mpr (show i+1 ≤ _ from h)).trans (Nat.floor_le ge)⟩,rfl⟩

variable {L : Finset G} {C A : Set X} {m : X → X → ℝ} {k : ℕ}
omit [MeasurableSpace X] in
theorem high (t : IsTransfer L C A (2*k) m) (g : G) (hg : g ∈ L) (x : X) :
    share L m g x ≤ 1 := by
  apply (Finset.single_le_sum (f := fun i => share L m i x)
    (fun i _ => t.share_nonneg i x) hg).trans
  rw [t.outgoing]
  split <;> simp

def outgoing (L : Finset G) (q : ℕ) (m : X → X → ℝ) (x : X) :=
  list L q (fun g => share L m g x)

def incoming (L : Finset G) (q : ℕ) (m : X → X → ℝ) (y : X) :=
  list L q (fun g => share L m g (g⁻¹ • y))

omit [MeasurableSpace X] in
theorem enough (t : IsTransfer L C A (2*k) m) (q : ℕ) (big : L.card < q)
    {x : X} (hx : x ∈ C) : q+1 ≤ (outgoing L q m x).card := by
  unfold outgoing
  rw [count _ _ _ (fun i _ => t.share_nonneg i x) (fun i hi => high t i hi x)]
  let f (i : G) := ((2*q : ℕ) : ℝ) * share L m i x
  have h := Finset.sum_le_sum (s := L) (fun i _ => (Nat.lt_floor_add_one (f i)).le)
  have e : ∑ i ∈ L, f i = ((2*q : ℕ) : ℝ) := by
    unfold f
    rw [← Finset.mul_sum,t.outgoing,ite_eq_left hx,mul_one]
  rw [e,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum,
    ← Nat.cast_add,Nat.cast_le] at h
  change q+1 ≤ ∑ i ∈ L, ⌊f i⌋₊
  omega

omit [MeasurableSpace X] in
theorem room (t : IsTransfer L C A (2*k) m) (q : ℕ) (y : X) :
    k * (incoming L q m y).card ≤ q := by
  have h := t.incoming y
  have pos := Nat.cast_pos (α := ℝ) |>.mpr t.positive
  have b : (↑(2*k : ℕ) : ℝ) * (∑ i ∈ L, share L m i (i⁻¹ • y)) ≤ 1 := by
    rw [mul_comm]
    exact ((le_div_iff₀ pos).mp h).trans (by split <;> simp)
  unfold incoming
  rw [count _ _ _ (fun i _ => t.share_nonneg i _) (fun i hi => high t i hi _)]
  have w := Finset.sum_le_sum (s := L) (fun i _ => Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*q)) (t.share_nonneg i (i⁻¹ • y))))
  rw [← Nat.cast_sum,← Finset.mul_sum] at w
  have u := mul_le_mul_of_nonneg_left w pos.le
  rw [mul_left_comm] at u
  have v := u.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) b)
  rw [← Nat.cast_mul,Nat.cast_le,Nat.mul_assoc] at v
  exact Nat.le_of_mul_le_mul_left v (by decide)

end Units
end SparseErrors
