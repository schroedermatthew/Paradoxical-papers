import Paper10.NullSets
import Paper10.Toward
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Paper 10: a one-ended function in a four-regular forest (proof of Proposition 13)

As in [CMT16, Theorem 1.5(1)], we construct a Borel function `p` along the edges for which almost every vertex has only finitely many
descendants. Here is a direct construction for four-regular forests. Let `T n` be a Borel set of measure at most `(2 / 3) ^ n` such that every
point has distance at most `2 n` from it, and let `q n` be a function along the edges that walks toward `T n`. The walk from the points of
`T n` to `T (n + 1)` covers a set `Q n` of measure at most `(2 n + 3) (2 / 3) ^ n`. Almost every point lies in only finitely many of these
sets. Let `N x` be the last one, and put `p x = q (N x + 1) x`. Along `p` the number `N` never decreases, and while it is constant the distance
to `T (N + 1)` decreases. So a potential increases with every step, and a point has only descendants at a bounded distance.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X}

/-- The points on the walks from the points of `S` to `T`. -/
def walked {T : Set X} {r : ℕ} (hT : ∀ x, ∃ y ∈ T, y ∈ ball G r x) (S : Set X) (q : X → X) : Set X :=
  {v | ∃ x ∈ S, ∃ k ≤ distTo hT x, q^[k] x = v}

section Walked

variable {T S : Set X} {r : ℕ} (hT : ∀ x, ∃ y ∈ T, y ∈ ball G r x) {q : X → X}

theorem subset_walked : S ⊆ walked hT S q := fun x hx => ⟨x, hx, 0, Nat.zero_le _, rfl⟩

/-- The walk continues until it reaches `T`. -/
theorem walked_step (hq : ∀ x, distTo hT x ≠ 0 → distTo hT (q x) + 1 = distTo hT x) {v : X} (hv : v ∈ walked hT S q) (hvT : v ∉ T) :
    q v ∈ walked hT S q := by
  obtain ⟨x, hx, k, hk, rfl⟩ := hv
  refine ⟨x, hx, k + 1, ?_, iterate_succ_apply' q k x⟩
  have h1 := distTo_iterate hT hq hk
  have h2 : distTo hT (q^[k] x) ≠ 0 := fun h => hvT (distTo_eq_zero hT h)
  omega

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X]

omit [MeasurableEq X] in
theorem rel_iterate (hr : ∀ x, R.r x (q x)) (k : ℕ) (x : X) : R.r x (q^[k] x) := by
  induction k with
  | zero => exact R.refl x
  | succ k ih => rw [iterate_succ_apply']; exact R.equiv.trans ih (hr _)

theorem measurableSet_walked (hG : R.IsGraph G) (hTm : MeasurableSet T) (hS : MeasurableSet S) (hq : Measurable q) (hr : ∀ x, R.r x (q x)) :
    MeasurableSet (walked hT S q) := by
  have hm := measurable_distTo hT hG hTm
  have h : walked hT S q = {v | ∃ k : ℕ, ∃ x, R.r v x ∧ (x ∈ S ∧ k ≤ distTo hT x ∧ q^[k] x = v)} := by
    ext v
    exact ⟨fun ⟨x, h1, k, h2, h3⟩ => ⟨k, x, h3 ▸ R.equiv.symm (rel_iterate hr k x), h1, h2, h3⟩, fun ⟨k, x, _, h1, h2, h3⟩ => ⟨x, h1, k, h2, h3⟩⟩
  rw [h]
  refine (Measurable.exists fun k => R.measurable_exists measurable_id ?_).setOf
  refine (hS.mem.comp measurable_snd).and (Measurable.and ?_ ?_)
  · exact (measurableSet_le measurable_const (hm.comp measurable_snd)).mem
  · exact ((hq.iterate k).comp measurable_snd).eq measurable_fst

/-- The measure of the set of these points is at most `(r + 1) μ(S)`. -/
theorem measure_walked_le (hG : R.IsGraph G) (hTm : MeasurableSet T) (hS : MeasurableSet S) (hq : Measurable q) (hr : ∀ x, R.r x (q x)) :
    μ (walked hT S q) ≤ (r + 1 : ℕ) * μ S := by
  have hrel : Measurable fun s : X × X => ∃ k ≤ r, q^[k] s.2 = s.1 :=
    Measurable.exists fun k => measurable_const.and (((hq.iterate k).comp measurable_snd).eq measurable_fst)
  have h1 := R.mul_measure_le (S := fun v x => ∃ k ≤ r, q^[k] x = v) hrel
    (fun v x ⟨k, _, h⟩ => h ▸ R.equiv.symm (rel_iterate hr k x)) (measurableSet_walked hT hG hTm hS hq hr) hS (a := 1) (b := (r + 1 : ℕ)) ?_ ?_
  · rwa [one_mul] at h1
  · rintro v ⟨x, hx, k, hk, h⟩
    have h2 : (1 : ℕ∞) ≤ {y | (∃ k ≤ r, q^[k] y = v) ∧ y ∈ S}.encard :=
      one_le_encard_iff_nonempty.2 ⟨x, ⟨k, hk.trans (distTo_le hT x), h⟩, hx⟩
    exact_mod_cast ENat.toENNReal_le.2 h2
  · intro x _
    have h2 : {v | (∃ k ≤ r, q^[k] x = v) ∧ v ∈ walked hT S q}.encard ≤ (r + 1 : ℕ) := by
      classical
      have h3 : {v | (∃ k ≤ r, q^[k] x = v) ∧ v ∈ walked hT S q} ⊆ (((Finset.range (r + 1)).image fun k => q^[k] x : Finset X) : Set X) := by
        rintro v ⟨⟨k, hk, h⟩, -⟩
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), h⟩)
      refine (encard_le_encard h3).trans ?_
      rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast Finset.card_image_le.trans (le_of_eq (Finset.card_range _))
    exact_mod_cast ENat.toENNReal_le.2 h2

end Walked

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {φ : X → ℝ}

/-- **A one-ended function.** In a four-regular forest there is a Borel function `p` along the edges such that, outside a null set that is a
union of components, no point returns to itself under `p` and every point has only finitely many descendants. -/
theorem exists_one_ended [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hac : G.IsAcyclic)
    (hreg : ∀ x, (G.neighborSet x).ncard = 4) :
    ∃ Z, ∃ p : X → X, MeasurableSet Z ∧ μ Z = 0 ∧ (∀ x y, R.r x y → x ∈ Z → y ∈ Z) ∧ Measurable p ∧ (∀ x, G.Adj x (p x)) ∧
      ∀ x ∉ Z, (∀ k, 0 < k → p^[k] x ≠ x) ∧ {y | ∃ k, p^[k] y = x}.Finite := by
  classical
  have hne : ∀ x, (G.neighborSet x).Nonempty := fun x => (ncard_pos (hG.finite x)).1 (by rw [hreg]; norm_num)
  choose T hTm hT hTμ using exists_net hG hφ hφm hac hreg
  choose q hqm hq using fun n => exists_toward (hT n) hG hφ hφm (hTm n) hne
  have hqr : ∀ n x, R.r x (q n x) := fun n x => hG.rel (hq n x).1
  -- the walks from `T n` to `T (n + 1)`
  let Q : ℕ → Set X := fun n => walked (hT (n + 1)) (T n) (q (n + 1))
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => measurableSet_walked _ hG (hTm _) (hTm n) (hqm (n + 1)) (hqr (n + 1))
  have hQμ : ∀ n, μ.real (Q n) ≤ (2 * n + 3) * (2 / 3) ^ n := fun n => by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ (T n)))
      (measure_walked_le (hT (n + 1)) hG (hTm _) (hTm n) (hqm (n + 1)) (hqr (n + 1)))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    refine h1.trans ?_
    push_cast
    calc (2 * ((n : ℝ) + 1) + 1) * μ.real (T n) ≤ (2 * ((n : ℝ) + 1) + 1) * (2 / 3) ^ n := mul_le_mul_of_nonneg_left (hTμ n) (by positivity)
      _ = (2 * n + 3) * (2 / 3) ^ n := by ring
  -- almost every point lies in only finitely many of them
  have hsum : ∑' n, μ (Q n) ≠ ∞ := by
    have h1 : Summable fun n : ℕ => (2 * (n : ℝ) + 3) * (2 / 3) ^ n := by
      have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 / 3 : ℝ)) (by norm_num)).mul_left 2
      have h3 := (summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left 3
      refine (h2.add h3).congr fun n => ?_
      rw [pow_one]; ring
    refine ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hQμ n)
  obtain ⟨Z, hZm, hZ0, hZs, hZ⟩ := R.exists_null (ae_finite_setOfPred_mem hsum)
  -- the number `N x` of the last one
  have hex : ∀ x, ∃ n, x ∈ Z ∨ ∀ m, n < m → x ∉ Q m := fun x => by
    by_cases hx : x ∈ Z
    · exact ⟨0, .inl hx⟩
    · obtain ⟨n, hn⟩ := (hZ x hx).bddAbove
      exact ⟨n, .inr fun m hm h => absurd (hn h) (not_le.2 hm)⟩
  let N : X → ℕ := fun x => Nat.find (hex x)
  have hNm : Measurable N := measurable_find hex fun n =>
    (hZm.mem.or (Measurable.forall fun m => measurable_const.imp (hQm m).mem.not)).setOf
  have hN1 : ∀ x ∉ Z, ∀ m, N x < m → x ∉ Q m := fun x hx => (Nat.find_spec (hex x)).resolve_left hx
  have hN2 : ∀ x ∉ Z, x ∈ Q (N x) := by
    intro x hx
    by_cases h0 : N x = 0
    · rw [h0]
      -- every point has distance zero from `T 0`
      refine subset_walked _ ?_
      obtain ⟨y, hy, h1⟩ := hT 0 x
      rwa [show y = x from h1] at hy
    · have h1 := Nat.find_min (hex x) (Nat.sub_one_lt h0)
      push Not at h1
      obtain ⟨m, hm, h2⟩ := h1.2
      have h3 : m ≤ N x := not_lt.1 fun h => hN1 x hx m h h2
      have h4 : m = N x := by change N x - 1 < m at hm; omega
      rwa [h4] at h2
  let p : X → X := fun x => q (N x + 1) x
  have hpm : Measurable p := by
    have h1 : Measurable fun s : ℕ × X => q (s.1 + 1) s.2 := measurable_from_prod_countable_right fun n => hqm (n + 1)
    exact h1.comp (hNm.prodMk measurable_id)
  have hpr : ∀ x, R.r x (p x) := fun x => hqr _ x
  have hpZ : ∀ x ∉ Z, p x ∉ Z := fun x hx h => hx (hZs _ _ (R.equiv.symm (hpr x)) h)
  -- the potential
  let P : X → ℕ := fun x => ∑ m ∈ Finset.range (N x), (2 * m + 3) + (2 * (N x + 1) - distTo (hT (N x + 1)) x)
  have hstep : ∀ x ∉ Z, P x + 1 ≤ P (p x) := by
    intro x hx
    have h1 : x ∉ T (N x + 1) := fun h => hN1 x hx (N x + 1) (Nat.lt_succ_self _) (subset_walked _ h)
    have h2 : distTo (hT (N x + 1)) x ≠ 0 := fun h => h1 (distTo_eq_zero _ h)
    have h3 : p x ∈ Q (N x) := walked_step _ (fun y => (hq (N x + 1) y).2) (hN2 x hx) h1
    have h4 : N x ≤ N (p x) := not_lt.1 fun h => hN1 _ (hpZ x hx) _ h h3
    have h5 := (hq (N x + 1) x).2 h2
    have h6 := distTo_le (hT (N x + 1)) x
    rcases eq_or_lt_of_le h4 with h7 | h7
    · change ∑ m ∈ Finset.range (N x), (2 * m + 3) + (2 * (N x + 1) - distTo (hT (N x + 1)) x) + 1 ≤
        ∑ m ∈ Finset.range (N (p x)), (2 * m + 3) + (2 * (N (p x) + 1) - distTo (hT (N (p x) + 1)) (p x))
      rw [← h7]
      change distTo (hT (N x + 1)) (p x) + 1 = _ at h5
      omega
    · have h8 : ∑ m ∈ Finset.range (N x + 1), (2 * m + 3) ≤ ∑ m ∈ Finset.range (N (p x)), (2 * m + 3) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono h7)
      rw [Finset.sum_range_succ] at h8
      change ∑ m ∈ Finset.range (N x), (2 * m + 3) + (2 * (N x + 1) - distTo (hT (N x + 1)) x) + 1 ≤
        ∑ m ∈ Finset.range (N (p x)), (2 * m + 3) + _
      omega
  have hiter : ∀ (k : ℕ), ∀ x ∉ Z, p^[k] x ∉ Z ∧ P x + k ≤ P (p^[k] x) := by
    intro k x hx
    induction k with
    | zero => exact ⟨hx, le_rfl⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      have := hstep _ ih.1
      exact ⟨hpZ _ ih.1, by omega⟩
  refine ⟨Z, p, hZm, hZ0, hZs, hpm, fun x => (hq _ x).1, fun x hx => ⟨fun k hk h => ?_, ?_⟩⟩
  · have := (hiter k x hx).2
    rw [h] at this; omega
  · -- descendants lie in a ball
    refine (finite_ball (n := P x) hG.finite).subset (s := ball G (P x) x) ?_
    rintro y ⟨k, rfl⟩
    have hy : y ∉ Z := fun h => hx (hZs _ _ (rel_iterate hpr k y) h)
    have h1 := (hiter k y hy).2
    have h2 : ∀ j, p^[j] y ∈ ball G j y := fun j => by
      induction j with
      | zero => exact rfl
      | succ j ih => rw [iterate_succ_apply']; exact .inr ⟨_, ih, (hq _ _).1⟩
    exact ball_mono (by omega) (ball_symm (h2 k))

end Paper10
