import Mathlib.Analysis.PSeries
import Paper7.BarrierKraft
import Paper7.BarrierGrowth

/-! # Paper 7 §13.2. Numerical estimates for the prescribed pieces -/

open Filter Topology

namespace Paper7.Growth

noncomputable def enlarged (w : ℕ → ℝ) (r : ℕ) := w r + 1/((r:ℝ)+1)^2

theorem summable_enlarged {w : ℕ → ℝ} (hw : Summable w) : Summable (enlarged w) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr
    (show 1 < (2:ℕ) by omega))
  unfold enlarged
  simpa [one_div] using hw.add h

/-- The choice can be made simultaneously at all indices, hence at odd indices. -/
theorem blocks {q : ℝ} (hq : 1 < q) (K : ℕ) {v : ℕ → ℝ}
    (h0 : ∀ r, 0 < v r) (hs : Summable v) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ j, 2*j+K+2 ≤ N j ∧
      (∑ r ∈ Finset.Ico (N j) (N (j+2)), v r) ≤ 1/q^(j+2) := by
  have hq' : 0 < q := by linarith
  have e (j : ℕ) := ((tendsto_sum_nat_add v).eventually_lt_const
    (show 0 < 1/q^(j+2) by positivity))
  choose T hT using fun j => eventually_atTop.1 (e j)
  let M (j : ℕ) := (Finset.range (j+1)).sup T
  let N (j : ℕ) := 2*j+K+2+M j
  refine ⟨N,?_,?_⟩
  · intro i j h
    have le : M i ≤ M j := Finset.sup_mono (Finset.range_mono (by omega))
    unfold N
    omega
  intro j
  have le : T j ≤ M j := Finset.le_sup (f := T) (Finset.mem_range.mpr (by omega))
  have le' : T j ≤ N j := by unfold N; omega
  refine ⟨by unfold N; omega,?_⟩
  rw [Finset.sum_Ico_eq_sum_range]
  have tail : Summable (fun i => v (N j+i)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff (N j)).mpr hs
  apply (tail.sum_le_tsum _ (fun i _ => (h0 _).le)).trans
  simpa [Nat.add_comm] using (hT j (N j) le').le

variable {q : ℕ} [NeZero q]

theorem lengths {v : ℕ → ℝ} (hq : 1 < (q:ℝ)) (h0 : ∀ r, 0 < v r)
    (s : Finset ℕ) (j : ℕ) (hs : ∑ r ∈ s, v r ≤ 1/(q:ℝ)^(j+2)) :
    (∀ r ∈ s, j+2 ≤ digits q (v r) ∧ v r ≤ 1) ∧
    (∑ r ∈ s, (1:ℝ)/q^(digits q (v r)-j)) ≤ 1/(q:ℝ)^2 ∧
    ∃ w : ℕ → ℕ → Fin q, PrefixCode s (fun r => digits q (v r)-j) w := by
  have hq' : 0 < (q:ℝ) := by linarith
  have le (r : ℕ) (hr : r ∈ s) : j+2 ≤ digits q (v r) ∧ v r ≤ 1 := by
    have ht := (Finset.single_le_sum (f := v) (fun i _ => (h0 i).le) hr).trans hs
    have hv : v r ≤ 1 := ht.trans (by rw [div_le_iff₀ (by positivity),one_mul]; exact one_le_pow₀ hq.le)
    have h := (digits_bounds hq (h0 r) hv).1.trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at h
    exact ⟨(pow_le_pow_iff_right₀ hq).mp h,hv⟩
  have kraft : (∑ r ∈ s, (1:ℝ)/q^(digits q (v r)-j)) ≤ 1/(q:ℝ)^2 := by
    calc
      _ ≤ ∑ r ∈ s, (q:ℝ)^j * v r := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [div_le_iff₀ (by positivity),mul_right_comm,← pow_add,
          Nat.add_sub_of_le (by have := (le r hr).1; omega)]
        exact (digits_bounds hq (h0 r) (le r hr).2).1
      _ ≤ (q:ℝ)^j * (1/q^(j+2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  exact ⟨le,kraft,finite_kraft s _ (kraft.trans
    (by rw [div_le_iff₀ (by positivity),one_mul]; exact one_le_pow₀ hq.le))⟩


omit [NeZero q] in
/-- At a large enough radius the prescribed subtree actually fits and its
terminal layer has at least the required number of vertices. -/
theorem terminal_count (hq : 1 < (q:ℝ)) {v : ℝ} (hv : 0 < v) (h1 : v ≤ 1)
    {j r K : ℕ} (hj : j ≤ digits q v) (hr : digits q v + K+2 ≤ r) :
    digits q v-j ≤ r-j-K-2 ∧ v*q^r ≤ (q:ℝ)^(K+3)*q^(r-j-K-2-(digits q v-j)) := by
  refine ⟨by omega,?_⟩
  let L := r-j-K-2-(digits q v-j)
  have e : (q:ℝ)^r = q^(digits q v)*q^(K+2+L) := by
    rw [← pow_add]
    congr 1
    unfold L
    omega
  calc
    v*q^r = ((q:ℝ)^(digits q v)*v)*q^(K+2+L) := by rw [e]; ring
    _ ≤ (q:ℝ)*q^(K+2+L) := mul_le_mul_of_nonneg_right (digits_bounds hq hv h1).2
      (by positivity)
    _ = _ := by rw [pow_add _ _ L, pow_succ _ (K+2)]; unfold L; ring

theorem interval {N : ℕ → ℕ} (hm : StrictMono N) {r : ℕ} (hr : N 1 ≤ r) :
    ∃ j, Odd j ∧ r ∈ Finset.Ico (N j) (N (j+2)) := by
  let s := (Finset.range (r+1)).filter fun j => Odd j ∧ N j ≤ r
  have h : s.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((hm.id_le 1).trans hr)),odd_one,hr⟩⟩
  let j := s.max' h
  obtain ⟨-,hj,hle⟩ := Finset.mem_filter.mp (s.max'_mem h)
  refine ⟨j,hj,Finset.mem_Ico.mpr ⟨hle,?_⟩⟩
  by_contra! hne
  have mem : j+2 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((hm.id_le _).trans hne)),hj.add_even even_two,hne⟩
  have bad : j+2 ≤ j := s.le_max' _ mem
  omega


/-- The numerical part of Proposition 3. The only counting inputs for the
last implication are the degree upper bound and the bound on the number
of terminal vertices per distinct section point. -/
theorem prescription (hq : 1 < (q:ℝ)) (K : ℕ)
    {w : ℕ → ℝ} (hw : ∀ r, 0 ≤ w r) (hs : Summable w) :
    ∃ (N : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (words : ℕ → ℕ → ℕ → Fin q),
      StrictMono N ∧ (∀ j, 2*j+K+2 ≤ N j) ∧
      (∀ j, PrefixCode (Finset.Ico (N j) (N (j+2))) (d j) (words j)) ∧
      (∀ᶠ r in atTop, ∃ j, Odd j ∧ r ∈ Finset.Ico (N j) (N (j+2)) ∧
        d j r ≤ r-j-K-2) ∧
      ∀ (a : ℕ → ℝ) (C M : ℝ), 0 < M → (∀ r, 0 ≤ a r) →
        (∀ᶠ r in atTop, a r ≤ C*(q:ℝ)^r) →
        (∀ j, Odd j → ∀ r ∈ Finset.Ico (N j) (N (j+2)), d j r ≤ r-j-K-2 →
          (q:ℝ)^(r-j-K-2-d j r) ≤ M * a r) →
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, c*w r*q^r ≤ a r) ∧
        Tendsto (fun r => a r ^ ((r:ℝ)⁻¹)) atTop (𝓝 (q:ℝ)) := by
  let v := enlarged w
  have hv (r : ℕ) : 1/((r:ℝ)+1)^2 ≤ v r := le_add_of_nonneg_left (hw r)
  have h0 (r : ℕ) : 0 < v r := lt_of_lt_of_le (by positivity) (hv r)
  obtain ⟨N,hm,hn⟩ := blocks hq K h0 (summable_enlarged hs)
  let d (j r : ℕ) := digits q (v r) - j
  have L (j : ℕ) := lengths hq h0 _ j (hn j).2
  choose words hp using fun j => (L j).2.2
  refine ⟨N,d,words,hm,fun j => (hn j).1,hp,?_,?_⟩
  · filter_upwards [fits hq K,eventually_ge_atTop (N 1)] with r h r1
    obtain ⟨j,hj,hjr⟩ := interval hm r1
    obtain ⟨h₁,h₂⟩ := (L j).1 _ hjr
    exact ⟨j,hj,hjr,(terminal_count hq (h0 r) h₂ (by omega : j ≤ digits q (v r))
      (h _ (hv r))).1⟩
  intro a C M hM ha up count
  let c := 1/((q:ℝ)^(K+3)*M)
  have hq' : 0 < (q:ℝ) := by linarith
  have hc : 0 < c := by unfold c; positivity
  have low : ∀ᶠ r in atTop, c*v r*q^r ≤ a r := by
    filter_upwards [fits hq K,eventually_ge_atTop (N 1)] with r h r1
    obtain ⟨j,hj,hjr⟩ := interval hm r1
    obtain ⟨h₁,h₂⟩ := (L j).1 _ hjr
    obtain ⟨fit,t⟩ := terminal_count hq (h0 r) h₂ (by omega : j ≤ digits q (v r))
      (h _ (hv r))
    have le := t.trans (mul_le_mul_of_nonneg_left (count j hj r hjr fit) (by positivity))
    unfold c
    rw [mul_assoc,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    simpa only [mul_left_comm,mul_comm,mul_assoc] using le
  constructor
  · refine ⟨c,hc,?_⟩
    filter_upwards [low] with r hr
    have h : w r ≤ v r := le_add_of_nonneg_right (by positivity)
    exact le_trans (by gcongr) hr
  apply root_rate hq hc ha _ up
  filter_upwards [low] with r hr
  apply (div_le_iff₀ (by positivity : 0 < ((r:ℝ)+1)^2)).mp
  calc
    c*(q:ℝ)^r / ((r:ℝ)+1)^2 = c*(1/((r:ℝ)+1)^2)*q^r := by ring
    _ ≤ _ := le_trans (by have := hv r; gcongr) hr

end Paper7.Growth
