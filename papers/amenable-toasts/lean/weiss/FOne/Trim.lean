import FOne.Base

/-! # Trimming a finite weighted graph -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace FOne

variable {V : Type*}

/-- Finite coarea inequality. Peel off the minimum of `g` on `u` and remove a
minimizer. Only edges leaving `u` contribute to this layer of the positive part. -/
private theorem trim_coarea (q : V → V → ℝ) (hn : ∀ x y, 0 ≤ q x y)
    (s : Finset V) (d : V → ℝ)
    (hcut : ∀ u ⊆ s, (∑ x ∈ u, d x) ≤ ∑ x ∈ u, ∑ y ∈ s \ u, q x y)
    (u : Finset V) (hu : u ⊆ s) (g : V → ℝ)
    (hg : ∀ x ∈ u, 0 ≤ g x) (hz : ∀ x ∈ s, x ∉ u → g x = 0) :
    (∑ x ∈ u, d x * g x) ≤ ∑ x ∈ u, ∑ y ∈ s, q x y * max (g x - g y) 0 := by
  induction u using Finset.strongInductionOn generalizing g with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨z, hzu, hmin⟩ := u.exists_min_image g hne
    let h (x : V) := if x ∈ u then g x - g z else 0
    have h0 : h z = 0 := by simp [h, hzu]
    have hpos (x : V) (hx : x ∈ u.erase z) : 0 ≤ h x := by
      have hxu := (mem_erase.mp hx).2
      simpa [h, hxu] using hmin x hxu
    have hoff (x : V) (_ : x ∈ s) (hx : x ∉ u.erase z) : h x = 0 := by
      by_cases he : x = z
      · exact he ▸ h0
      · have hxu : x ∉ u := fun hxu => hx (mem_erase.mpr ⟨he, hxu⟩)
        simp [h, hxu]
    have hrec := ih _ (erase_ssubset hzu) ((erase_subset z u).trans hu) h hpos hoff
    rw [sum_erase u (a := z) (f := fun x => d x * h x) (by simp [h0])] at hrec
    have hrec' := hrec.trans (sum_le_sum_of_subset_of_nonneg (erase_subset z u)
      (fun x _ _ => sum_nonneg fun y _ => mul_nonneg (hn x y) (le_max_right _ _)))
    calc
      _ = (∑ x ∈ u, d x * h x) + (∑ x ∈ u, d x) * g z := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun x hx => ?_
        simp [h, hx, ← mul_add]
      _ ≤ (∑ x ∈ u, ∑ y ∈ s, q x y * max (h x - h y) 0) +
          (∑ x ∈ u, ∑ y ∈ s \ u, q x y) * g z :=
        add_le_add hrec' (mul_le_mul_of_nonneg_right (hcut u hu) (hg z hzu))
      _ = _ := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun x hx => ?_
        rw [sum_mul, sdiff_eq_filter, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun y hy => ?_
        by_cases hyu : y ∈ u
        · simp [h, hx, hyu, sub_sub_sub_cancel_right]
        · simp [h, hx, hyu, hz y hy hyu, max_eq_left (hg x hx),
            max_eq_left (sub_nonneg.mpr (hmin x hx)), ← mul_add]

private theorem trim_swap {q : V → V → ℝ} (hs : ∀ x y, q x y = q y x)
    (s t : Finset V) :
    (∑ x ∈ s, ∑ y ∈ t, q x y) = ∑ y ∈ t, ∑ x ∈ s, q y x := by
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hs x y

variable [Fintype V]

private theorem trim_row {w : V → ℝ} {q : V → V → ℝ} (hn : ∀ x y, 0 ≤ q x y)
    (hr : ∀ x, (∑ y, q x y) ≤ w x) (s : Finset V) (x : V) :
    (∑ y ∈ s, q x y) ≤ w x :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun y _ _ => hn x y)).trans (hr x)

/-- Minimize the outgoing weight minus `a` times the vertex weight.
Comparing the minimum with the value after deleting `u` gives the cut bound. -/
private theorem trim_choose (w : V → ℝ) (q : V → V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : ∀ x y, 0 ≤ q x y) (hs : ∀ x y, q x y = q y x)
    (hr : ∀ x, (∑ y, q x y) ≤ w x)
    (t : Finset V) (a : ℝ) (ha1 : a ≤ 1)
    (ht : (∑ x ∈ tᶜ, w x) * 4 < a * (∑ x, w x)) :
    ∃ s : Finset V, s.Nonempty ∧ s ⊆ t ∧
      ∀ u ⊆ s, (∑ x ∈ u, ((∑ y ∈ sᶜ, q x y) - a * w x)) ≤
        ∑ x ∈ u, ∑ y ∈ s \ u, q x y := by
  let cost (s : Finset V) := ∑ x ∈ s, ((∑ y ∈ sᶜ, q x y) - a * w x)
  have hneg : cost t < 0 := by
    have hq : (∑ x ∈ t, ∑ y ∈ tᶜ, q x y) ≤ ∑ y ∈ tᶜ, w y := by
      rw [trim_swap hs]
      exact sum_le_sum fun y _ => trim_row hn hr t y
    have h0 : 0 ≤ ∑ y ∈ tᶜ, w y := sum_nonneg fun y _ => hw y
    rw [← sum_add_sum_compl t w] at ht
    unfold cost
    rw [sum_sub_distrib, ← mul_sum]
    linarith only [ht, hq, h0, mul_le_mul_of_nonneg_right ha1 h0]
  obtain ⟨s, hst, hmin⟩ := t.powerset.exists_min_image cost t.powerset_nonempty
  rw [mem_powerset] at hst
  refine ⟨s, ?_, hst, ?_⟩
  · have hlt := (hmin t t.mem_powerset_self).trans_lt hneg
    apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [cost] at hlt
  · intro u hu
    have hdel : cost (s \ u) =
        (∑ x ∈ s \ u, ((∑ y ∈ sᶜ, q x y) - a * w x)) +
          ∑ x ∈ u, ∑ y ∈ s \ u, q x y := by
      rw [trim_swap hs u (s \ u), ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      linarith only [sum_add_sum_compl (s \ u) (q x), sum_add_sum_compl s (q x),
        sum_sdiff (f := q x) hu]
    have hle := hmin (s \ u) (mem_powerset.mpr (sdiff_subset.trans hst))
    rw [hdel, sum_sdiff_eq_sub hu] at hle
    unfold cost at hle
    linarith only [hle]

/-- Young's inequality in the oriented form needed for the coarea bound. -/
private theorem trim_young {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    a * max (x ^ 2 - y ^ 2) 0 ≤ (x - y) ^ 2 + a ^ 2 * x ^ 2 := by
  rw [mul_max_of_nonneg _ _ ha, mul_zero]
  refine max_le ?_ (by positivity)
  linarith only [sq_nonneg (x - y - a * x), mul_nonneg ha (sq_nonneg (x - y))]

private theorem trim_variation {w : V → ℝ} {q : V → V → ℝ}
    (hn : ∀ x y, 0 ≤ q x y) (hr : ∀ x, (∑ y, q x y) ≤ w x)
    (s : Finset V) {a : ℝ} (ha : 0 ≤ a) (f : V → ℝ) :
    a * (∑ x ∈ s, ∑ y ∈ s, q x y * max (f x ^ 2 - f y ^ 2) 0) ≤
      (∑ x ∈ s, ∑ y ∈ s, q x y * (f x - f y) ^ 2) +
        a ^ 2 * (∑ x ∈ s, w x * f x ^ 2) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ y ∈ s, (q x y * (f x - f y) ^ 2 + q x y * (a ^ 2 * f x ^ 2)) := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [mul_left_comm a (q x y), ← mul_add]
      exact mul_le_mul_of_nonneg_left (trim_young ha _ _) (hn x y)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, mul_left_comm (a ^ 2) (w x)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (trim_row hn hr s x)
        (by positivity)) _

/-- The two orientations of the boundary have equal energy for the zero extension. -/
private theorem trim_energy {q : V → V → ℝ} (hs : ∀ x y, q x y = q y x)
    (s : Finset V) (f : V → ℝ) (hf : ∀ x, x ∉ s → f x = 0) :
    (∑ x, ∑ y, q x y * (f x - f y) ^ 2) =
      (∑ x ∈ s, ∑ y ∈ s, q x y * (f x - f y) ^ 2) +
        2 * (∑ x ∈ s, (∑ y ∈ sᶜ, q x y) * f x ^ 2) := by
  let e (x y : V) := q x y * (f x - f y) ^ 2
  have esymm (x y : V) : e x y = e y x := by
    unfold e
    rw [hs x y, sub_sq_comm]
  have off : (∑ x ∈ sᶜ, ∑ y ∈ sᶜ, e x y) = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    simp [e, hf x (mem_compl.mp hx), hf y (mem_compl.mp hy)]
  have cross : (∑ x ∈ s, ∑ y ∈ sᶜ, e x y) =
      ∑ x ∈ s, (∑ y ∈ sᶜ, q x y) * f x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y hy => ?_
    simp [e, hf y (mem_compl.mp hy)]
  change (∑ x, ∑ y, e x y) = (∑ x ∈ s, ∑ y ∈ s, e x y) + _
  rw [← sum_add_sum_compl s (fun x => ∑ y, e x y)]
  simp_rw [← sum_add_sum_compl s (e _), sum_add_distrib]
  rw [trim_swap esymm (sᶜ) s, off, cross]
  ring

/-- A large set contains a nonempty subset on which small internal energy
controls the full energy of every function supported there. -/
theorem trim {V : Type*} [Fintype V] [Nonempty V] (w : V → ℝ) (q : V → V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : ∀ x y, 0 ≤ q x y) (hs : ∀ x y, q x y = q y x)
    (hr : ∀ x, (∑ y, q x y) ≤ w x)
    (T : Set V) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (ht : (∑ x, w x * ind (x ∉ T)) * 4 < a * (∑ x, w x)) :
    ∃ S : Set V, S.Nonempty ∧ S ⊆ T ∧
      ∀ f : V → ℝ, (∀ x, x ∉ S → f x = 0) →
        (∑ x ∈ Finset.univ.filter (· ∈ S), ∑ y ∈ Finset.univ.filter (· ∈ S),
          q x y * (f x - f y)^2) ≤ a^2 * (∑ x, w x * (f x)^2) →
        (∑ x, ∑ y, q x y * (f x - f y)^2) ≤ 10 * a * (∑ x, w x * (f x)^2) := by
  let t := univ.filter (· ∈ T)
  have hout : (∑ x, w x * ind (x ∉ T)) = ∑ x ∈ tᶜ, w x := by
    unfold t
    rw [compl_eq_univ_sdiff, ← filter_not, sum_filter]
    simp [ind, mul_ite]
  rw [hout] at ht
  obtain ⟨s, hne, hst, hcut⟩ := trim_choose w q hw hn hs hr t a ha1 ht
  refine ⟨↑s, coe_nonempty.mpr hne, fun _ hx => (mem_filter.mp (hst hx)).2, ?_⟩
  intro f hf he
  simp only [mem_coe, filter_mem_eq_of_subset (subset_univ s)] at he
  have hnorm : (∑ x ∈ s, w x * f x ^ 2) = ∑ x, w x * f x ^ 2 := by
    refine sum_subset (subset_univ s) fun x _ hx => ?_
    simp [hf x hx]
  -- Sum the deletion bound over the levels of f², then apply Young's inequality.
  have hc := trim_coarea q hn s _ hcut s Subset.rfl (fun x => f x ^ 2)
    (fun x _ => sq_nonneg _) (fun _ hx hx' => (hx' hx).elim)
  simp only [sub_mul, mul_assoc a, sum_sub_distrib, ← mul_sum, hnorm] at hc
  have hv := trim_variation hn hr s ha.le f
  rw [hnorm] at hv
  have hb : (∑ x ∈ s, (∑ y ∈ sᶜ, q x y) * f x ^ 2) ≤
      3 * a * (∑ x, w x * f x ^ 2) := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [(mul_le_mul_of_nonneg_left hc ha.le).trans hv, he]
  rw [trim_energy hs s f hf]
  have h0 : 0 ≤ ∑ x, w x * f x ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have han := mul_nonneg ha.le h0
  calc
    _ ≤ 7 * a * (∑ x, w x * f x ^ 2) := by
      linarith only [he, hb, mul_le_mul_of_nonneg_right ha1 han]
    _ ≤ _ := by linarith only [han]

end FOne
