import Weiss.Vary.Elliptic
import FOne.Trim

/-! # Localization with a separate row budget, adapted from `FOne.Localize` -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

open FOne (Vec Skew ind trim)
namespace Weiss.Vary

variable {V : Type*} {m : ℕ}

/-- Use the potential difference on internal pairs. Elsewhere only the
coordinate `j` carries the prescribed flux. -/
private def locFlow (S : Set V) (c : V → V → Vec m) (f : V → ℝ)
    (z : Fin m → S → ℝ) (j : Fin m) (x y : V) (i : Fin m) : ℝ :=
  if h : x ∈ S ∧ y ∈ S then z j ⟨x, h.1⟩ - z j ⟨y, h.2⟩
  else if i = j then c x y i * (f x + f y) else 0

private theorem locFlow_skew (S : Set V) {c : V → V → Vec m} (hc : Skew c)
    (f : V → ℝ) (z : Fin m → S → ℝ) (j : Fin m) :
    Skew (locFlow S c f z j) := by
  intro x y i
  by_cases h : x ∈ S ∧ y ∈ S
  · simp only [locFlow, dif_pos h, dif_pos h.symm, neg_sub]
  · have h' : ¬(y ∈ S ∧ x ∈ S) := fun h' => h h'.symm
    simp only [locFlow, dif_neg h, dif_neg h']
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, hc x y i, add_comm (f y), neg_mul]
    · simp [hij]

variable [Fintype V]

private theorem loc_filter (S : Set V) (g : V → ℝ) :
    (∑ x ∈ univ.filter (· ∈ S), g x) = ∑ x : S, g x :=
  sum_subtype _ (p := fun x => x ∈ S) (by simp) g

private theorem loc_support (S : Set V) (g : V → ℝ) (hg : ∀ x, x ∉ S → g x = 0) :
    (∑ x, g x) = ∑ x : S, g x := by
  rw [← loc_filter]
  refine (sum_subset (filter_subset _ _) fun x hx hx' => hg x ?_).symm
  exact fun h => hx' (mem_filter.mpr ⟨hx, h⟩)

/-- On an exterior pair the divergence identity holds term by term.
The remaining sum is exactly the equation on the subtype. -/
private theorem locFlow_div (S : Set V) (Q c : V → V → Vec m)
    (f : V → ℝ) (z : Fin m → S → ℝ)
    (hz : ∀ j (x : S), (∑ y : S, (∑ i, Q x y i) * (z j x - z j y)) =
      ∑ y : S, Q x y j * c x y j * (f x + f y)) (j : Fin m) (x : V) :
    (∑ y, ∑ i, Q x y i * locFlow S c f z j x y i) =
      ∑ y, Q x y j * c x y j * (f x + f y) := by
  have hout (y : V) (h : ¬(x ∈ S ∧ y ∈ S)) :
      (∑ i, Q x y i * locFlow S c f z j x y i) =
        Q x y j * c x y j * (f x + f y) := by
    simp [locFlow, h, mul_ite, mul_assoc]
  by_cases hx : x ∈ S
  · rw [← sub_eq_zero, ← sum_sub_distrib]
    rw [loc_support S _ (fun y hy => sub_eq_zero.mpr (hout y fun h => hy h.2))]
    rw [sum_sub_distrib, sub_eq_zero]
    refine Eq.trans ?_ (hz j ⟨x, hx⟩)
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    simp [locFlow, hx, y.property]
  · exact sum_congr rfl fun y _ => hout y fun h => hx h.1

/-- Keep the exact contribution of internal pairs and bound all other
pairs by a nonnegative function on the entire product. -/
private theorem loc_sum_le (S : Set V) (a b : V → V → ℝ)
    (hb : ∀ x y, 0 ≤ b x y)
    (hout : ∀ x y, ¬(x ∈ S ∧ y ∈ S) → a x y ≤ b x y) :
    (∑ x, ∑ y, a x y) ≤ (∑ x : S, ∑ y : S, a x y) + ∑ x, ∑ y, b x y := by
  let g (x y : V) := if x ∈ S ∧ y ∈ S then a x y else 0
  have hg : (∑ x, ∑ y, g x y) = ∑ x : S, ∑ y : S, a x y := by
    rw [loc_support S _ (by intro x hx; simp [g, hx])]
    refine sum_congr rfl fun x _ => ?_
    rw [loc_support S _ (by intro y hy; simp [g, hy])]
    exact sum_congr rfl fun y _ => if_pos ⟨x.property, y.property⟩
  rw [← hg, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h : x ∈ S ∧ y ∈ S
  · simpa only [g, if_pos h] using le_add_of_nonneg_right (a := a x y) (hb x y)
  · simpa only [g, if_neg h, zero_add] using hout x y h

private theorem locFlow_component (S : Set V) {Q c : V → V → Vec m}
    (hn : ∀ x y i, 0 ≤ Q x y i) (hb : ∀ x y i, |c x y i| ≤ 16)
    (f : V → ℝ) (hf : ∀ x, x ∉ S → f x = 0) (z : Fin m → S → ℝ) (j : Fin m) :
    (∑ x, ∑ y, ∑ i, Q x y i * (locFlow S c f z j x y i) ^ 2) ≤
      (∑ x : S, ∑ y : S, (∑ i, Q x y i) * (z j x - z j y) ^ 2) +
        256 * (∑ x, ∑ y, Q x y j * (f x - f y) ^ 2) := by
  have hout (x y : V) (h : ¬(x ∈ S ∧ y ∈ S)) :
      (∑ i, Q x y i * (locFlow S c f z j x y i) ^ 2) ≤
        256 * (Q x y j * (f x - f y) ^ 2) := by
    have he : (f x + f y) ^ 2 = (f x - f y) ^ 2 := by
      by_cases hx : x ∈ S
      · simp [hf y (fun hy => h ⟨hx, hy⟩)]
      · simp [hf x hx]
    have hsq := sq_le_sq' (abs_le.mp (hb x y j)).1 (abs_le.mp (hb x y j)).2
    norm_num at hsq
    simp only [locFlow, dif_neg h, ite_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_zero,
      Fintype.sum_ite_eq', mul_pow, he]
    rw [mul_left_comm (256 : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (hn x y j)
  have h := loc_sum_le S (fun x y => ∑ i, Q x y i * (locFlow S c f z j x y i) ^ 2)
    (fun x y => 256 * (Q x y j * (f x - f y) ^ 2))
    (fun x y => mul_nonneg (by norm_num) (mul_nonneg (hn x y j) (sq_nonneg _))) hout
  refine h.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    simp [locFlow, x.property, y.property]
  · simp_rw [mul_sum]

/-- The exterior contribution summed over `j` is at most 16² times the full energy. -/
private theorem locFlow_energy {M : ℝ} (S : Set V) {Q c : V → V → Vec m}
    (hn : ∀ x y i, 0 ≤ Q x y i) (hb : ∀ x y i, |c x y i| ≤ 16)
    (f : V → ℝ) (hf : ∀ x, x ∉ S → f x = 0) (z : Fin m → S → ℝ) (t : ℝ)
    (he : (∑ x, ∑ y, (∑ i, Q x y i) * (f x - f y) ^ 2) ≤ 10 * t * M)
    (hz : (∑ j, ∑ x : S, ∑ y : S, (∑ i, Q x y i) * (z j x - z j y) ^ 2) ≤
      100000 / t ^ 2) :
    (∑ j, ∑ x, ∑ y, ∑ i, Q x y i * (locFlow S c f z j x y i) ^ 2) ≤
      100000 / t ^ 2 + 3000 * t * M := by
  have h := sum_le_sum (s := univ) fun j _ => locFlow_component S hn hb f hf z j
  have hreindex : (∑ j, ∑ x, ∑ y, Q x y j * (f x - f y) ^ 2) =
      ∑ x, ∑ y, (∑ i, Q x y i) * (f x - f y) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp_rw [sum_mul]
  rw [sum_add_distrib, ← mul_sum, hreindex] at h
  refine h.trans (add_le_add hz ?_)
  have he0 : 0 ≤ ∑ x, ∑ y, (∑ i, Q x y i) * (f x - f y) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (sum_nonneg fun i _ => hn x y i) (sq_nonneg _)
  linarith only [he, he0]

/-- Trim for the averaged kernel, solve on the retained subtype, and extend
the test function by zero and the flux using the prescribed exterior data. -/
theorem localized_test {V : Type*} [Fintype V] [Nonempty V] {m : ℕ} {M : ℝ} (hm : 0 < M)
    (w : V → ℝ) (Q c : V → V → Vec m)
    (hw : ∀ x, 0 ≤ w x) (hn : ∀ x y i, 0 ≤ Q x y i)
    (hs : ∀ x y i, Q x y i = Q y x i)
    (hr : ∀ x i, (∑ y, Q x y i) ≤ w x)
    (hbudget : ∀ x, (∑ y, ∑ i, Q x y i) ≤ M * w x)
    (hc : Skew c) (hb : ∀ x y i, |c x y i| ≤ 16)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (T : Set V) (hp : ∀ x ∈ T, 0 < w x)
    (hT : (∑ x, w x * ind (x ∉ T)) * 4 < t * (∑ x, w x)) :
    ∃ (f : V → ℝ) (l : Fin m → V → V → Vec m),
      (∀ x, x ∉ T → f x = 0) ∧
      (∑ x, w x * f x ^ 2) = 1 ∧
      (∑ x, ∑ y, (∑ i, Q x y i) * (f x - f y)^2) ≤ 10 * t * M ∧
      (∀ j, Skew (l j)) ∧
      (∀ j x, (∑ y, ∑ i, Q x y i * l j x y i) =
        ∑ y, Q x y j * c x y j * (f x + f y)) ∧
      (∑ j, ∑ x, ∑ y, ∑ i, Q x y i * (l j x y i)^2) ≤
        100000 / t^2 + 3000 * t * M := by
  let q (x y : V) := (∑ i, Q x y i) / M
  have hqn (x y : V) : 0 ≤ q x y :=
    div_nonneg (sum_nonneg fun i _ => hn x y i) hm.le
  have hqs (x y : V) : q x y = q y x := by
    unfold q
    exact congrArg (· / M) (sum_congr rfl fun i _ => hs x y i)
  have hrow (x : V) : (∑ y, q x y) ≤ w x := by
    unfold q
    rw [← sum_div, div_le_iff₀ hm, mul_comm]
    exact hbudget x
  obtain ⟨S, hne, hST, htrim⟩ :=
    trim w q hw hqn hqs hrow T t ht ht1 hT
  have : Nonempty S := hne.to_subtype
  -- Restricting to S preserves the row bounds and gives strictly positive weights.
  have hrS (x : S) (i : Fin m) : (∑ y : S, Q x y i) ≤ w x := by
    rw [← loc_filter S (fun y => Q x y i)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun y _ _ => hn x y i)).trans (hr x i)
  have hbudgetS (x : S) : (∑ y : S, ∑ i, Q x y i) ≤ M * w x := by
    rw [← loc_filter S (fun y => ∑ i, Q x y i)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun y _ _ => sum_nonneg (fun i _ => hn x y i))).trans (hbudget x)
  obtain ⟨g, z, hnorm, he, hdiv, hz⟩ := low_test (V := S) hm
    (fun x => w x) (fun x y => Q x y) (fun x y => c x y)
    (fun x => hp x (hST x.property)) (fun x y => hn x y) (fun x y => hs x y)
    hrS hbudgetS (fun x y => hc x y) (fun x y => hb x y) t ht ht1
  let f (x : V) := if hx : x ∈ S then g ⟨x, hx⟩ else 0
  have hf (x : V) (hx : x ∉ S) : f x = 0 := dif_neg hx
  have hfg (x : S) : f x = g x := dif_pos x.property
  have hnorm' : (∑ x, w x * f x ^ 2) = 1 := by
    rw [loc_support S _ (by intro x hx; simp [hf x hx])]
    simp_rw [hfg]
    exact hnorm
  -- Trimming controls the average energy. Undo the normalization by M.
  have he' : (∑ x, ∑ y, (∑ i, Q x y i) * (f x - f y) ^ 2) ≤ 10 * t * M := by
    have hint : (∑ x ∈ univ.filter (· ∈ S), ∑ y ∈ univ.filter (· ∈ S),
        q x y * (f x - f y) ^ 2) ≤ t ^ 2 * (∑ x, w x * f x ^ 2) := by
      rw [hnorm', mul_one]
      simp_rw [loc_filter, hfg]
      exact he
    have hfull := htrim f hf hint
    rw [hnorm', mul_one] at hfull
    simp_rw [q, div_mul_eq_mul_div, ← sum_div] at hfull
    exact (div_le_iff₀ hm).mp hfull
  refine ⟨f, locFlow S c f z, fun x hx => hf x (fun h => hx (hST h)),
    hnorm', he', locFlow_skew S hc f z, locFlow_div S Q c f z ?_,
    locFlow_energy S hn hb f hf z t he' hz⟩
  simp_rw [hfg]
  exact hdiv

end Weiss.Vary
