import SparseErrors.Density
import Mathlib.Data.Int.Interval

/-! # §§1 and 4.1. Frequencies on intervals and samples with frequent visits -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X]


/-- The error of a unit step is the jump of the interval index. -/
theorem jump (N : ℤ) (pos : 0 < N) (x : ℤ) :
    (if (x+1)/N ≠ x/N then (1:ℤ) else 0) = (x+1)/N - x/N := by
  have a := (Int.ediv_eq_iff_of_pos pos).mp (rfl : x/N = x/N)
  by_cases h : x+1 < x/N*N+N
  · have e := (Int.ediv_eq_iff_of_pos pos).mpr (show x/N*N ≤ x+1 ∧ _ from ⟨by omega,h⟩)
    simp [e]
  have e : (x+1)/N = x/N+1 := (Int.ediv_eq_iff_of_pos pos).mpr (by rw [add_mul,one_mul]; omega)
  simp [e]

/-- The count times the interval width differs from sample length by
less than one width, independently of the starting point. -/
theorem interval_sample (N : ℤ) (pos : 0 < N) (x : ℤ) (n : ℕ) :
    let missed := fun i : ℕ => (x+i+1)/N ≠ (x+i)/N
    |(((Finset.range n).filter missed).card : ℤ) * N - n| < N := by
  intro missed
  have e : (((Finset.range n).filter missed).card : ℤ) = (x+n)/N - x/N := by
    have sum := Finset.sum_range_sub (fun i : ℕ => (x+i)/N) n
    simp only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero] at sum
    rw [← sum,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa [missed] using jump N pos (x+i)
  rw [e,sub_mul,abs_lt]
  have a := (Int.ediv_eq_iff_of_pos pos).mp (rfl : x/N = x/N)
  have b := (Int.ediv_eq_iff_of_pos pos).mp (rfl : (x+n)/N = (x+n)/N)
  omega

theorem visits_mono {C D : Set X} (s : C ⊆ D) (B : Finset G) (x : X) :
    visits C B (· • x) ≤ visits D B (· • x) :=
  Finset.card_le_card fun _ hg =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,s (Finset.mem_filter.mp hg).2⟩

/-- Any sequence of base points is allowed as long as the proportions
of visits to A stay bounded below. -/
theorem relative {B : ℕ → Finset G} (f : LeftFolner B) {A C : Set X}
    (zero : Tendsto (fun j => density C (B j)) atTop (𝓝 0)) (x : ℕ → X)
    (δ : ℝ) (pos : 0 < δ)
    (often : ∀ᶠ j in atTop, δ * (B j).card ≤ visits A (B j) (· • x j)) :
    Tendsto (fun j => (visits (A ∩ C) (B j) (· • x j) : ℝ) / visits A (B j) (· • x j))
      atTop (𝓝 0) := by
  have lim := zero.div_const δ
  rw [zero_div] at lim
  apply tendsto_const_nhds.squeeze' lim (Eventually.of_forall
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  apply often.mono
  intro j hj
  have p : (0:ℝ) < (B j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (f.nonempty j))
  have sub : visits (A ∩ C) (B j) (· • x j) ≤ visits C (B j) (· • x j) :=
    visits_mono Set.inter_subset_right _ _
  have high : (visits C (B j) (· • x j) : ℝ) / (B j).card ≤ density C (B j) := by
    unfold density
    refine le_csSup ?_ ⟨x j,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨y,rfl⟩
    rw [div_le_iff₀ p,one_mul,Nat.cast_le]
    exact Finset.card_filter_le _ _
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr sub) (Nat.cast_nonneg _))
  apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos pos p) hj)
  rw [div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right high pos.le

end SparseErrors
