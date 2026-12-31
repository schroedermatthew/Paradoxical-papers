import Mathlib.Algebra.Order.Field.Subfield
import Paper11.FlatLaws

/-!
# Paper 11: the common quantile coupling of two finite laws (Section 11.2)

Two finite laws with probabilities in a field `K` of real numbers are laid out on the unit interval in the order of their values. The lengths of the intersections of the two
families of intervals form a coupling with entries in `K`, and its cost is the quantile distance. A small rational proportion of the product coupling makes all entries positive.
-/

namespace Paper11

open Set MeasureTheory ProbabilityTheory Filter Topology ENNReal

/-- The law with the values `x i` and the probabilities `p i`. -/
noncomputable def law {ι : Type*} [Fintype ι] (p x : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)

theorem isProbabilityMeasure_law {ι : Type*} [Fintype ι] {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) : IsProbabilityMeasure (law p x) := ⟨by
  rw [law, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, h1, ENNReal.ofReal_one]⟩

open Classical in
theorem cdf_law {ι : Type*} [Fintype ι] {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (t : ℝ) : cdf (law p x) t = ∑ i, if x i ≤ t then p i else 0 := by
  have := isProbabilityMeasure_law (x := x) hp h1
  have h0 : ∀ i, 0 ≤ if x i ≤ t then p i else 0 := fun i => by split_ifs; exacts [hp i, le_rfl]
  have h2 : ENNReal.ofReal (cdf (law p x) t) = ENNReal.ofReal (∑ i, if x i ≤ t then p i else 0) := by
    rw [ofReal_cdf, law, sum_apply, ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    by_cases h : x i ≤ t
    · rw [indicator_of_mem (show x i ∈ Iic t from h), ite_eq_left h, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (show x i ∉ Iic t from h), ite_eq_right h, mul_zero, ENNReal.ofReal_zero]
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (Finset.sum_nonneg fun i _ => h0 i)).1 h2

section Layout

variable {m : ℕ} (p : Fin m → ℝ)

/-- The left end of the interval number `k`. -/
noncomputable def leftEnd (k : ℕ) : ℝ := ∑ i : Fin m, if i.1 < k then p i else 0

theorem leftEnd_zero : leftEnd p 0 = 0 := by simp [leftEnd]
theorem leftEnd_last (h1 : ∑ i, p i = 1) : leftEnd p m = 1 := by simp [leftEnd, h1]

theorem leftEnd_succ (i : Fin m) : leftEnd p (i.1 + 1) = leftEnd p i.1 + p i := by
  have h1 : ∀ j : Fin m, (if j.1 < i.1 + 1 then p j else 0) = (if j.1 < i.1 then p j else 0) + if j = i then p i else 0 := fun j => by
    by_cases h : j = i
    · subst h; simp
    · have h2 : j.1 ≠ i.1 := fun h' => h (Fin.ext h')
      rw [ite_eq_right h, add_zero]
      exact if_congr (by omega) rfl rfl
  rw [leftEnd, leftEnd, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]

variable {p}

theorem monotone_leftEnd (hp : ∀ i, 0 ≤ p i) : Monotone (leftEnd p) := fun k l hkl => Finset.sum_le_sum fun i _ => by
  split_ifs with h h'
  · exact le_rfl
  · omega
  · exact hp i
  · exact le_rfl

/-- The interval number `i`. -/
noncomputable def slot (p : Fin m → ℝ) (i : Fin m) : Set ℝ := Ioc (leftEnd p i.1) (leftEnd p (i.1 + 1))

theorem measurableSet_slot (i : Fin m) : MeasurableSet (slot p i) := measurableSet_Ioc

theorem slot_disjoint (hp : ∀ i, 0 ≤ p i) : Pairwise (Function.onFun Disjoint (slot p)) := fun i j hij => by
  rcases lt_or_gt_of_ne fun h => hij (Fin.ext h) with h | h
  · exact disjoint_left.2 fun u hu hu' => absurd (hu.2.trans (monotone_leftEnd hp h)) (not_le.2 hu'.1)
  · exact disjoint_left.2 fun u hu hu' => absurd (hu'.2.trans (monotone_leftEnd hp h)) (not_le.2 hu.1)

theorem iUnion_slot (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) : ⋃ i, slot p i = Ioc 0 1 := by
  refine Subset.antisymm (iUnion_subset fun i => ?_) fun u hu => ?_
  · refine Ioc_subset_Ioc ?_ ?_
    · rw [← leftEnd_zero p]; exact monotone_leftEnd hp (Nat.zero_le _)
    · rw [← leftEnd_last p h1]; exact monotone_leftEnd hp i.2
  · classical
    have h2 : ∃ k, u ≤ leftEnd p k := ⟨m, by rw [leftEnd_last p h1]; exact hu.2⟩
    have h3 : Nat.find h2 ≠ 0 := fun h => by
      have h4 := Nat.find_spec h2
      rw [h, leftEnd_zero] at h4; exact absurd hu.1 (not_lt.2 h4)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
    have h5 : k < m := by
      have h6 : Nat.find h2 ≤ m := Nat.find_min' h2 (by rw [leftEnd_last p h1]; exact hu.2)
      omega
    refine mem_iUnion.2 ⟨⟨k, h5⟩, not_le.1 fun h => ?_, ?_⟩
    · have h7 : Nat.find h2 ≤ k := Nat.find_min' h2 h
      omega
    · have h6 := Nat.find_spec h2; rw [hk] at h6; exact h6

/-- **The quantile on the interval number `i`** is the value number `i`. -/
theorem quant_law (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {x : Fin m → ℝ} (hx : Monotone x) {i : Fin m} {u : ℝ} (hu : u ∈ slot p i) (hu1 : u < 1) :
    quant (law p x) u = x i := by
  classical
  have h0 : 0 < u := lt_of_le_of_lt (by rw [← leftEnd_zero p]; exact monotone_leftEnd hp (Nat.zero_le _)) hu.1
  have h2 : ∀ t, quant (law p x) u ≤ t ↔ x i ≤ t := fun t => by
    rw [quant_le_iff _ h0 hu1, cdf_law hp h1]
    constructor
    · intro h
      by_contra ht
      refine absurd (lt_of_lt_of_le hu.1 h) (not_lt.2 (Finset.sum_le_sum fun j _ => ?_))
      split_ifs with h3 h4
      · exact le_rfl
      · exact absurd ((hx (show i ≤ j from not_lt.1 h4)).trans h3) ht
      · exact hp j
      · exact le_rfl
    · intro h
      refine hu.2.trans (Finset.sum_le_sum fun j _ => ?_)
      split_ifs with h3 h4
      · exact le_rfl
      · exact absurd ((hx (show j ≤ i from Nat.lt_succ_iff.1 h3)).trans h) h4
      · exact hp j
      · exact le_rfl
  exact le_antisymm ((h2 _).2 le_rfl) ((h2 _).1 le_rfl)

/-- The quantile distance of two finite laws as a sum over the intersections of the intervals. -/
theorem qdist_slots {n : ℕ} {q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (h1 : ∑ i, p i = 1) (h2 : ∑ j, q j = 1) {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) : qdist (law p x) (law q y) = ∑ i, ∑ j, volume (slot p i ∩ slot q j) * ENNReal.ofReal |x i - y j| := by
  have h3 : Ioc (0 : ℝ) 1 = ⋃ v : Fin m × Fin n, slot p v.1 ∩ slot q v.2 := by
    ext u
    have h4 : u ∈ Ioc (0 : ℝ) 1 ↔ ∃ i, u ∈ slot p i := by rw [← iUnion_slot hp h1, mem_iUnion]
    have h5 : u ∈ Ioc (0 : ℝ) 1 ↔ ∃ i, u ∈ slot q i := by rw [← iUnion_slot hq h2, mem_iUnion]
    rw [mem_iUnion]
    constructor
    · intro hu
      obtain ⟨i, hi⟩ := h4.1 hu
      obtain ⟨j, hj⟩ := h5.1 hu
      exact ⟨(i, j), hi, hj⟩
    · rintro ⟨v, hv, -⟩
      exact h4.2 ⟨v.1, hv⟩
  have hd : Pairwise (Function.onFun Disjoint fun v : Fin m × Fin n => slot p v.1 ∩ slot q v.2) := fun v w hvw => by
    by_cases h : v.1 = w.1
    · exact (slot_disjoint hq fun h' => hvw (Prod.ext h h')).mono inter_subset_right inter_subset_right
    · exact (slot_disjoint hp h).mono inter_subset_left inter_subset_left
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff, measure_singleton]
  have h6 : ∀ v : Fin m × Fin n, ∫⁻ u in slot p v.1 ∩ slot q v.2, ENNReal.ofReal |quant (law p x) u - quant (law q y) u| =
      volume (slot p v.1 ∩ slot q v.2) * ENNReal.ofReal |x v.1 - y v.2| := fun v => by
    have hm := (measurableSet_slot (p := p) v.1).inter (measurableSet_slot (p := q) v.2)
    have h7 : ∫⁻ u in slot p v.1 ∩ slot q v.2, ENNReal.ofReal |quant (law p x) u - quant (law q y) u| =
        ∫⁻ _ in slot p v.1 ∩ slot q v.2, ENNReal.ofReal |x v.1 - y v.2| := by
      refine setLIntegral_congr_fun_ae hm ?_
      filter_upwards [hne] with u hu hu'
      have h8 : u ≤ 1 := hu'.1.2.trans (by rw [← leftEnd_last p h1]; exact monotone_leftEnd hp v.1.2)
      have h9 := lt_of_le_of_ne h8 hu
      rw [quant_law hp h1 hx hu'.1 h9, quant_law hq h2 hy hu'.2 h9]
    rw [h7, setLIntegral_const, mul_comm]
  have h10 := lintegral_iUnion (μ := volume) (fun v : Fin m × Fin n => (measurableSet_slot (p := p) v.1).inter (measurableSet_slot (p := q) v.2)) hd
    fun u => ENNReal.ofReal |quant (law p x) u - quant (law q y) u|
  rw [qdist, restrict_Ioo_eq_restrict_Ioc, h3, h10, tsum_fintype, Finset.sum_congr rfl fun v _ => h6 v, Fintype.sum_prod_type]

end Layout

/-! ### The coupling -/

section Coupling

variable {K : Subfield ℝ} {m n : ℕ} (p : Fin m → K) (q : Fin n → K)

/-- The probabilities as real numbers. -/
def re (p : Fin m → K) (i : Fin m) : ℝ := p i

/-- The left ends belong to the field. -/
noncomputable def leftK (k : ℕ) : K := ∑ i : Fin m, if i.1 < k then p i else 0

theorem coe_leftK (k : ℕ) : (leftK p k : ℝ) = leftEnd (re p) k := by
  rw [leftK, leftEnd, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- The length of the intersection of two intervals of the layouts. -/
noncomputable def overlap (i : Fin m) (j : Fin n) : K := max (min (leftK p (i.1 + 1)) (leftK q (j.1 + 1)) - max (leftK p i.1) (leftK q j.1)) 0

theorem overlap_nonneg (i : Fin m) (j : Fin n) : 0 ≤ overlap p q i j := le_max_right _ _

theorem coe_overlap_nonneg (i : Fin m) (j : Fin n) : (0 : ℝ) ≤ overlap p q i j := overlap_nonneg p q i j

theorem coe_max (a b : K) : ((max a b : K) : ℝ) = max (a : ℝ) b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (show (a : ℝ) ≤ b from h)]
  · rw [max_eq_left h, max_eq_left (show (b : ℝ) ≤ a from h)]

theorem coe_min (a b : K) : ((min a b : K) : ℝ) = min (a : ℝ) b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (show (a : ℝ) ≤ b from h)]
  · rw [min_eq_right h, min_eq_right (show (b : ℝ) ≤ a from h)]

theorem volume_overlap (i : Fin m) (j : Fin n) : volume (slot (re p) i ∩ slot (re q) j) = ENNReal.ofReal (overlap p q i j) := by
  rw [slot, slot, Ioc_inter_Ioc, Real.volume_Ioc, overlap, coe_max]
  rw [show ((min (leftK p (i.1 + 1)) (leftK q (j.1 + 1)) - max (leftK p i.1) (leftK q j.1) : K) : ℝ) =
    ((min (leftK p (i.1 + 1)) (leftK q (j.1 + 1)) : K) : ℝ) - ((max (leftK p i.1) (leftK q j.1) : K) : ℝ) from rfl, coe_max, coe_min]
  simp only [coe_leftK]
  rw [show ((0 : K) : ℝ) = 0 from rfl]
  rcases le_total (min (leftEnd (re p) (i.1 + 1)) (leftEnd (re q) (j.1 + 1)) - max (leftEnd (re p) i.1) (leftEnd (re q) j.1)) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]; exact h
  · rw [max_eq_left h]

theorem overlap_comm (i : Fin m) (j : Fin n) : overlap p q i j = overlap q p j i := by rw [overlap, overlap, min_comm, max_comm (leftK p i.1)]

variable {p q}

theorem sum_overlap (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (h1 : ∑ i, p i = 1) (h2 : ∑ j, q j = 1) (i : Fin m) : ∑ j, overlap p q i j = p i := by
  have hp' : ∀ i, 0 ≤ re p i := hp
  have hq' : ∀ i, 0 ≤ re q i := hq
  have h1' : ∑ i, re p i = 1 := by have := congrArg (Subtype.val) h1; rwa [AddSubmonoidClass.coe_finsetSum] at this
  have h2' : ∑ i, re q i = 1 := by have := congrArg (Subtype.val) h2; rwa [AddSubmonoidClass.coe_finsetSum] at this
  have h3 : ENNReal.ofReal (∑ j, (overlap p q i j : ℝ)) = ENNReal.ofReal (re p i) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => coe_overlap_nonneg p q i j, ← Finset.sum_congr rfl fun j _ => volume_overlap p q i j,
      ← tsum_fintype (L := .unconditional _), ← measure_iUnion, ← inter_iUnion, iUnion_slot hq' h2', inter_eq_left.2 (by rw [← iUnion_slot hp' h1']; exact subset_iUnion _ i), slot, Real.volume_Ioc, leftEnd_succ, add_sub_cancel_left]
    · exact fun j j' hj => (slot_disjoint hq' hj).mono inter_subset_right inter_subset_right
    · exact fun j => (measurableSet_slot i).inter (measurableSet_slot j)
  have h4 := (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun j _ => coe_overlap_nonneg p q i j) (hp' i)).1 h3
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]; exact h4

/-- **The cost of the common quantile coupling is the quantile distance.** -/
theorem qdist_law (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (h1 : ∑ i, p i = 1) (h2 : ∑ j, q j = 1) {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : Monotone x)
    (hy : Monotone y) : qdist (law (re p) x) (law (re q) y) = ENNReal.ofReal (∑ i, ∑ j, (overlap p q i j : ℝ) * |x i - y j|) := by
  have h1' : ∑ i, re p i = 1 := by have := congrArg (Subtype.val) h1; rwa [AddSubmonoidClass.coe_finsetSum] at this
  have h2' : ∑ i, re q i = 1 := by have := congrArg (Subtype.val) h2; rwa [AddSubmonoidClass.coe_finsetSum] at this
  have h3 : ∀ i, 0 ≤ ∑ j, (overlap p q i j : ℝ) * |x i - y j| := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (coe_overlap_nonneg p q i j) (abs_nonneg _)
  rw [qdist_slots (show ∀ i, 0 ≤ re p i from hp) (show ∀ j, 0 ≤ re q j from hq) h1' h2' hx hy, ENNReal.ofReal_sum_of_nonneg fun i _ => h3 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (coe_overlap_nonneg p q i j) (abs_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [volume_overlap, ENNReal.ofReal_mul (coe_overlap_nonneg p q i j)]

/-- **The coupling of Lemma 18.** Two finite laws with probabilities in `K` have a coupling with positive entries in `K` whose cost is below the quantile distance plus `η`. -/
theorem exists_coupling (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (h1 : ∑ i, p i = 1) (h2 : ∑ j, q j = 1) {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : Monotone x)
    (hy : Monotone y) {η : ℝ} (hη : 0 < η) : ∃ c : Fin m → Fin n → K, (∀ i j, 0 < c i j) ∧ (∀ i, ∑ j, c i j = p i) ∧ (∀ j, ∑ i, c i j = q j) ∧
      ENNReal.ofReal (∑ i, ∑ j, (c i j : ℝ) * |x i - y j|) < qdist (law (re p) x) (law (re q) y) + ENNReal.ofReal η := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).le
  have hq0 : ∀ j, 0 ≤ q j := fun j => (hq j).le
  let A : ℝ := ∑ i, ∑ j, (overlap p q i j : ℝ) * |x i - y j|
  let C : ℝ := ∑ i, ∑ j, (p i : ℝ) * q j * |x i - y j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (coe_overlap_nonneg p q i j) (abs_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp0 i) (hq0 j)) (abs_nonneg _)
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (η / (C + 1)) from lt_min one_pos (div_pos hη (by linarith)))
  have hr0' : (0 : K) < (r : K) := by exact_mod_cast hr0
  have hr1' : (r : K) < 1 := by
    have h3 : (r : ℝ) < 1 := lt_of_lt_of_le hr1 (min_le_left _ _)
    have h4 : (r : ℚ) < 1 := by exact_mod_cast h3
    exact_mod_cast h4
  refine ⟨fun i j => (1 - r) * overlap p q i j + r * (p i * q j), fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr1'.le) (overlap_nonneg p q i j)) (mul_pos hr0' (mul_pos (hp i) (hq j)))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_overlap hp0 hq0 h1 h2, h2]; ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_congr rfl fun i _ => overlap_comm p q i j,
      sum_overlap hq0 hp0 h2 h1, h1]; ring
  · have h5 : ∑ i, ∑ j, (((1 - r) * overlap p q i j + r * (p i * q j) : K) : ℝ) * |x i - y j| = (1 - r) * A + r * C := by
      simp only [A, C, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [h5, qdist_law hp0 hq0 h1 h2 hx hy, ← ENNReal.ofReal_add hA hη.le, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    have h6 : (r : ℝ) * (C + 1) < η := by
      have h7 := lt_of_lt_of_le hr1 (min_le_right _ _)
      rwa [lt_div_iff₀ (by linarith)] at h7
    have h8 : 0 ≤ (r : ℝ) * A := mul_nonneg hr0.le hA
    change (1 - r) * A + r * C < A + η
    nlinarith

end Coupling

end Paper11
