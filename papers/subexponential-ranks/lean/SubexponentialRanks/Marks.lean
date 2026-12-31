import SubexponentialRanks.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # §§3–4. The availability induction and the final cost from the marked sets -/

noncomputable section
open scoped Classical
open Set Filter
namespace SubexponentialRanks
namespace Marking

variable {X : Type}

/-- Zero is reserved for a vertex outside all the disjoint marks. -/
def free (m : X → ℕ) (i : ℕ) (x : X) := m x = 0 ∨ i < m x

def weight (g m : X → ℕ) (z : ℕ → X) (i n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if free m i (z j) then (g (z j) : ℝ) else 0

def number (p : X → Prop) (z : ℕ → X) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if p (z j) then (1 : ℝ) else 0

def C : ℕ → ℝ
  | 0 => 1
  | i+1 => 2*C i*(1+4*((i:ℝ)+1))

theorem C_pos (i : ℕ) : 0 < C i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => rw [C]; positivity

theorem change (g m : X → ℕ) (z : ℕ → X) (i n : ℕ) (low : ∀ x, m x = i+1 → g x ≤ i+1) :
    weight g m z i n ≤ weight g m z (i+1) n +
      ((i:ℝ)+1) * number (fun x => m x = i+1) z n := by
  unfold weight number
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases e : m (z j) = i+1
  · simp only [e,free]
    have h : (g (z j) : ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast low _ e
    split_ifs <;> linarith
  · have a : free m i (z j) ↔ free m (i+1) (z j) := by unfold free; omega
    simp [e,a]

theorem free_bound (g m : X → ℕ) (z : ℕ → X) (i n : ℕ) (h : ∀ j, g (z j) ≤ i+1) :
    weight g m z i n ≤ ((i:ℝ)+1) * number (free m i) z n := by
  unfold weight number
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  split
  · rw [mul_one]
    exact_mod_cast h j
  · simp

variable [MeasurableSpace X] {R : X → X → Prop}

/-- Inputs to the end of Proposition 3. Marks are coded by their unique
positive index. The two path estimates are needed only on w-bounded rays.
The last one records the consequence of (5) and Lemma 2(i) when no mark is hit. -/
structure Data (R : X → X → Prop) where
  w : X → ℕ
  g : X → ℕ
  tag : X → ℕ
  mw : Measurable w
  mg : Measurable g
  mt : Measurable tag
  low : ∀ i x, tag x = i+1 → g x ≤ i+1
  H : ℕ → X → ℝ
  mH : ∀ i, Measurable (H i)
  pH : ∀ i x, 0 ≤ H i x
  eps : ℕ → ℝ
  L : ℕ → ℝ
  J : ℕ → ℕ
  first : ∀ i : ℕ, ((i:ℝ)+1) * C i * (1/L i + 2*eps i) ≤ 1/2
  second : ∀ i : ℕ, 2 * ((i:ℝ)+1) * C i * J i * eps i ≤ 1
  positive : ∀ z, Ray R z → (∃ b, ∀ j, w (z j) ≤ b) → ∀ j, 1 ≤ g (z j)
  sparse : ∀ z, Ray R z → (∃ b, ∀ j, w (z j) ≤ b) → ∀ i n : ℕ,
    number (fun x => tag x = i+1) z n ≤
      (1/L i + 2*eps i)*n + 4*weight g tag z (i+1) n + 2 + 2*H i (z 0)
  missed : ∀ z, Ray R z → (∃ b, ∀ j, w (z j) ≤ b) → ∀ i : ℕ,
    (∀ j, g (z j) ≤ i+1) → (∀ j, tag (z j) ≠ i+1) → ∀ n : ℕ,
      number (free tag i) z n ≤ (J i:ℝ) * (eps i * (n+(J i:ℝ)) + H i (z 0))

variable (D : Data R)

def F (x : X) : ℕ → ℝ
  | 0 => 0
  | i+1 => 2 * F x i + 4*C i*((i:ℝ)+1)*(1+D.H i x)

/-- The starting allowances in (7) are Borel and nonnegative. -/
theorem starting (i : ℕ) :
    (Measurable fun x => F D x i) ∧ ∀ x, 0 ≤ F D x i := by
  induction i with
  | zero => exact ⟨measurable_const,fun _ => le_rfl⟩
  | succ i ih =>
    constructor
    · simp only [F]
      exact (measurable_const.mul ih.1).add
        (measurable_const.mul (measurable_const.add (D.mH i)))
    intro x
    rw [F]
    have a := ih.2 x
    have b := D.pH i x
    have c := C_pos i
    positivity

/-- Inequality (7). The entrance term remains charged to the current
unmarked weight, never to the weight before the marking. -/
theorem available (z : ℕ → X) (ray : Ray R z) (bounded : ∃ b, ∀ j, D.w (z j) ≤ b)
    (i n : ℕ) : (n:ℝ) ≤ C i * weight D.g D.tag z i n + F D (z 0) i := by
  induction i with
  | zero =>
    rw [C,F,one_mul,add_zero]
    calc
      _ = ∑ _j ∈ Finset.range n, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have f : free D.tag 0 (z j) := by unfold free; omega
        rw [ite_eq_left f]
        exact_mod_cast D.positive z ray bounded j
  | succ i ih =>
    have cp := (C_pos i).le
    have a := change D.g D.tag z i n (D.low i)
    have b := D.sparse z ray bounded i n
    have c := D.first i
    have p : 0 ≤ (i:ℝ)+1 := by positivity
    have e := mul_le_mul_of_nonneg_left a cp
    have t := mul_le_mul_of_nonneg_left b (mul_nonneg cp p)
    have v := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg n)
    rw [C,F]
    linarith only [ih,e,t,v]

/-- A bounded path must hit the mark of every sufficiently large index. -/
theorem hit (z : ℕ → X) (ray : Ray R z) (bounded : ∃ b, ∀ j, D.w (z j) ≤ b)
    (i : ℕ) (low : ∀ j, D.g (z j) ≤ i+1) : ∃ j, D.tag (z j) = i+1 := by
  by_contra! miss
  let J := (D.J i : ℝ)
  let k := (i:ℝ)+1
  obtain ⟨n,hn⟩ := exists_nat_gt
    (2 * (C i * k * J * (D.eps i * J + D.H i (z 0)) + F D (z 0) i))
  have nn := available D z ray bounded i n
  have a := free_bound D.g D.tag z i n low
  have b := D.missed z ray bounded i low miss n
  have cp := (C_pos i).le
  have p : 0 ≤ (i:ℝ)+1 := by positivity
  have e := mul_le_mul_of_nonneg_left a cp
  have t := mul_le_mul_of_nonneg_left b (mul_nonneg cp p)
  have v := mul_le_mul_of_nonneg_right (D.second i) (Nat.cast_nonneg n)
  dsimp [J,k] at hn
  linarith only [hn,nn,e,t,v]

/-- Final cost of §4, given the two marker estimates and their Borel data. -/
theorem unbounded : Unbounded R (fun x => max (D.w x) (max (D.g x) (D.tag x))) := by
  refine ⟨D.mw.max (D.mg.max D.mt),?_⟩
  intro z ray b
  by_contra! e
  have h (i) := max_le_iff.mp (e i)
  have a (i) := max_le_iff.mp (h i).2
  obtain ⟨j,hj⟩ := hit D z ray ⟨b,fun i => (h i).1⟩ b (fun i => (a i).1.trans (Nat.le_succ b))
  have := (a j).2
  omega

end Marking

/-- Proposition 3, reduction after constructing the prediction and marking data. -/
theorem proposition3_of_marks {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {R : X → X → Prop} (G : LocallyFinite R) (D : Marking.Data R) :
    (∃ w, Unbounded R w) ∧ (∃ u, Ranks R u) :=
  ⟨⟨_,Marking.unbounded D⟩,(lemma1 G).mpr ⟨_,Marking.unbounded D⟩⟩

end SubexponentialRanks
