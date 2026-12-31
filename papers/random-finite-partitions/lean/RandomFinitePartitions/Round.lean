import RandomFinitePartitions.Reports

/-! # §2.2. Approximate a countable probability by a Borel report -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

open Topology

def overlap {A : Type} (u v : A → ℝ) := ∑' c, min (u c) (v c)

def Good (u : C → ℝ) (δ : ℝ) (p : Report) :=
  (∀ c ∈ p.active, 0 < u c) ∧ 1-δ ≤ overlap p.w u

theorem report_bounded {u : C → ℝ} (p : ∀ c, 0 ≤ u c) (s : HasSum u 1)
    {δ : ℝ} (d : 0 < δ) (l : δ ≤ 1) {F : Finset C} {m : ℕ}
    (h : 1 - δ/2 < ∑ c ∈ F, u c) (hm : (F.card:ℝ)/(δ/2) < m) :
    ∃ w, Good u δ w ∧ w.active ⊆ F ∧ w.den ≤ m := by
  have mp : 0 < (m:ℝ) := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (half_pos d).le) hm
  have hc : (F.card:ℝ)/(m:ℝ) < δ/2 := by
    rw [div_lt_iff₀ mp,mul_comm]
    exact (div_lt_iff₀ (half_pos d)).mp hm
  let w (c : C) := if c ∈ F then ⌊(m:ℝ) * u c⌋₊ else 0
  let v (c : C) := (w c : ℝ) / m
  have le (c) : v c ≤ u c := by
    apply (div_le_iff₀ mp).mpr
    rw [mul_comm]
    unfold w
    split
    · exact Nat.floor_le (mul_nonneg mp.le (p c))
    rw [Nat.cast_zero]
    exact mul_nonneg mp.le (p c)
  have low : 1-δ < ∑ c ∈ F, v c := by
    have a : ∑ c ∈ F, u c ≤ ∑ c ∈ F, (v c + 1/m) := by
      refine Finset.sum_le_sum fun c h => ?_
      rw [show v c = (⌊(m:ℝ) * u c⌋₊ : ℝ) / m by simp [v,w,h],
        ← add_div,le_div_iff₀ mp,mul_comm]
      exact (Nat.lt_floor_add_one _).le
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at a
    linarith
  let T := F.filter fun c => w c ≠ 0
  have mem (c) : c ∈ T ↔ w c ≠ 0 := by
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h => by by_contra e; simp [w,e] at h
  have ne : T.Nonempty := by
    by_contra no
    have eq : ∑ c ∈ F, v c = 0 := Finset.sum_eq_zero fun c _ => by
      have n : w c = 0 := by by_contra a; exact no ⟨_,(mem c).mpr a⟩
      simp [v,n]
    linarith
  let r : Report := ⟨T,w,mem,ne⟩
  have bound : (r.den : ℝ) / m ≤ 1 := by
    have a := (Finset.sum_le_sum (s := T) (fun c _ => le c)).trans
      (s.summable.sum_le_tsum T (fun c _ => p c))
    rw [s.tsum_eq] at a
    simpa [Report.den,r,Finset.sum_div,v] using a
  have high : (r.den : ℝ) ≤ m := by simpa using (div_le_iff₀ mp).mp bound
  refine ⟨r,⟨?_,?_⟩,Finset.filter_subset _ _,?_⟩
  · intro c a
    apply lt_of_lt_of_le _ (le c)
    exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ((mem _).mp a))) mp
  · have sm : Summable fun c => min (r.w c) (u c) :=
      Summable.of_nonneg_of_le (fun c => le_min (r.nonneg c) (p c))
        (fun c => min_le_right _ _) s.summable
    refine low.le.trans ((Finset.sum_le_sum ?_).trans (sm.sum_le_tsum F
      (fun c _ => le_min (r.nonneg _) (p _))))
    intro c _
    exact le_min (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr r.pos) high) (le c)
  · exact_mod_cast high

theorem report_exists {u : C → ℝ} (p : ∀ c, 0 ≤ u c) (s : HasSum u 1)
    {δ : ℝ} (d : 0 < δ) (l : δ ≤ 1) : ∃ w, Good u δ w := by
  obtain ⟨F,h⟩ := (s.eventually (lt_mem_nhds (show 1-δ/2 < 1 by linarith))).exists
  change 1 - δ/2 < ∑ c ∈ F, u c at h
  obtain ⟨m,hm⟩ := exists_nat_gt ((F.card:ℝ)/(δ/2))
  obtain ⟨w,q,_⟩ := report_bounded p s d l h hm
  exact ⟨w,q⟩

theorem select {A : Type} [MeasurableSpace A] (u : A → C → ℝ)
    (m : ∀ c, Measurable fun a => u a c) (p : ∀ a c, 0 ≤ u a c) (s : ∀ a, HasSum (u a) 1)
    {δ : ℝ} (d : 0 < δ) (l : δ ≤ 1) :
    ∃ w : A → Report, Measurable w ∧ ∀ a, Good (u a) δ (w a) := by
  have : Nonempty Report := by
    let v : C → ℕ := fun c => if c = (0,0) then 1 else 0
    exact ⟨⟨{(0,0)},v,fun c => by simp [v],Finset.singleton_nonempty _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat Report
  have hit (a : A) : ∃ n, Good (u a) δ (e n) := by
    obtain ⟨w,h⟩ := report_exists (p a) (s a) d l
    obtain ⟨n,rfl⟩ := he w
    exact ⟨n,h⟩
  have test (w : Report) : MeasurableSet {a | Good (u a) δ w} := by
    have ov : Measurable fun a => overlap w.w (u a) :=
      Measurable.tsum fun c => measurable_const.min (m c)
    exact ((Measurable.forall fun c => (measurable_const (a := c ∈ w.active)).imp
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (m c)).mem).and (measurableSet_le (measurable_const (a := 1-δ)) ov).mem).setOf
  exact ⟨fun a => e (Nat.find (hit a)),(measurable_of_countable e).comp
    (measurable_find hit fun i => test (e i)),fun a => Nat.find_spec (hit a)⟩

end RandomFinitePartitions.Coupling
