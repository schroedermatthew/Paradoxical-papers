import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Admissible scores on a finite chart

The finite independent-set calculation of Section 4 of
*Borel hyperfiniteness of amenable group actions*. The vertices may lie in
an arbitrary type. Only the chart is finite. The relation is symmetric,
and diagonal edges do not affect independence or the clique condition.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Shearer

variable {V : Type*} {R : V → V → Prop} {D K W U : Finset V} {z z' r : V → ℝ} {i : V}

/-- Independent sets ignore loops. -/
def Indep (R : V → V → Prop) (I : Finset V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ R i j

/-- Any two distinct vertices of the clique are adjacent. -/
def Clique (R : V → V → Prop) (K : Finset V) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, i ≠ j → R i j

/-- The signed independent-set polynomial evaluated on the scores. -/
def P (R : V → V → Prop) (z : V → ℝ) (W : Finset V) : ℝ :=
  ∑ I ∈ W.powerset.filter (Indep R), ∏ i ∈ I, -z i

/-- The equivalent alternating-sum formula of Section 4. -/
theorem P_eq_sum : P R z W =
    ∑ I ∈ W.powerset.filter (Indep R), (-1 : ℝ) ^ I.card * ∏ i ∈ I, z i := by
  simp only [P, prod_neg]

/-- Only data on the chart matter. Scores on it may vanish. -/
def Admissible (R : V → V → Prop) (D : Finset V) (z : V → ℝ) : Prop :=
  (∀ i ∈ D, 0 ≤ z i) ∧ ∀ W ⊆ D, 0 < P R z W

/-- The closed neighborhood inside the chart. -/
def closedNbr (R : V → V → Prop) (D : Finset V) (i : V) : Finset V :=
  D.filter (fun j => j = i ∨ R i j)

@[simp] theorem mem_closedNbr {j : V} : j ∈ closedNbr R D i ↔ j ∈ D ∧ (j = i ∨ R i j) :=
  mem_filter

theorem P_congr (hz : ∀ i ∈ W, z' i = z i) : P R z' W = P R z W := by
  refine sum_congr rfl fun I hI => prod_congr rfl fun i hi => ?_
  exact congrArg Neg.neg (hz i (mem_powerset.mp (mem_filter.mp hI).1 hi))

theorem Admissible.mono (h : Admissible R D z) (hW : W ⊆ D) : Admissible R W z :=
  ⟨fun i hi => h.1 i (hW hi), fun U hU => h.2 U (hU.trans hW)⟩

@[simp] theorem P_empty : P R z ∅ = 1 := by simp [P, sum_filter, Indep]

@[simp] theorem P_singleton : P R z {i} = 1 - z i := by
  unfold P
  rw [sum_filter, show ({i} : Finset V) = insert i ∅ from rfl,
    sum_powerset_insert (notMem_empty _)]
  simp [Indep, sub_eq_add_neg]

theorem Admissible.lt_one (h : Admissible R D z) (hi : i ∈ D) : z i < 1 := by
  have hp := h.2 {i} (singleton_subset_iff.mpr hi)
  rw [P_singleton] at hp
  exact sub_pos.mp hp

variable [DecidableEq V]

/-- Split the independent sets according to whether they contain the new vertex. -/
theorem P_insert (hsym : ∀ i j, R i j → R j i) (hi : i ∉ W) :
    P R z (insert i W) = P R z W - z i * P R z (W.filter (fun j => ¬ R i j)) := by
  unfold P
  rw [sum_filter, sum_powerset_insert hi, ← sum_filter, sub_eq_add_neg, ← neg_mul]
  refine congrArg (_ + ·) ?_
  rw [← sum_filter (fun I => Indep R (insert i I)), mul_sum]
  refine sum_congr ?_ ?_
  · ext I
    rw [mem_filter, mem_powerset, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hI, h⟩
      refine ⟨fun j hj => mem_filter.mpr ⟨hI hj, h i (mem_insert_self ..) j
        (mem_insert_of_mem hj) (by rintro rfl; exact hi (hI hj))⟩, ?_⟩
      exact fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    · rintro ⟨hI, h⟩
      refine ⟨hI.trans (filter_subset _ _), ?_⟩
      intro a ha b hb hn
      rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
      · exact (hn (ha'.trans hb'.symm)).elim
      · subst a
        exact (mem_filter.mp (hI hb')).2
      · subst b
        exact fun hab => (mem_filter.mp (hI ha')).2 (hsym _ _ hab)
      · exact h a ha' b hb' hn
  · intro I hI
    exact prod_insert (notMem_mono ((mem_powerset.mp (mem_filter.mp hI).1).trans (filter_subset _ _)) hi)

/-- The deletion identity. -/
theorem P_erase (hsym : ∀ i j, R i j → R j i) (hi : i ∈ W) :
    P R z W = P R z (W.erase i) - z i * P R z ((W.erase i).filter (fun j => ¬ R i j)) := by
  simpa only [insert_erase hi] using P_insert (z := z) hsym (notMem_erase i W)

private theorem avoid_eq (hW : W ⊆ D) (i : V) :
    W.filter (fun j => ¬ R i j) = W \ D.filter (R i) := by
  ext j
  simp only [mem_filter, mem_sdiff]
  exact ⟨fun ⟨hj, h⟩ => ⟨hj, fun h' => h h'.2⟩,
    fun ⟨hj, h⟩ => ⟨hj, fun e => h ⟨hW hj, e⟩⟩⟩

/-- Iterate a lower bound for one deletion without dividing any polynomials. -/
private theorem many_deletions {f : Finset V → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ U ⊆ W, ∀ i : V, q * f (U.erase i) ≤ f U) (T : Finset V) :
    q ^ T.card * f (W \ T) ≤ f W := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sdiff_insert, card_insert_of_notMem hi, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h _ sdiff_subset i) (pow_nonneg hq _)).trans ih

/-- A one-vertex lower bound for arbitrary scores bounded above by s.
Iterating on the smaller sets gives the power of 1 - 2s used for the neighborhood. -/
theorem initial_bound {m : ℕ} {s : ℝ} (hsym : ∀ i j, R i j → R j i)
    (hm : 0 < m) (hdeg : ∀ i ∈ D, (closedNbr R D i).card ≤ m)
    (hs : 0 ≤ s) (hsmall : 4 * (m : ℝ) * s < 1)
    (hz : ∀ i ∈ D, z i ≤ s) (hW : W ⊆ D) :
    0 < P R z W ∧ ∀ i : V, (1 - 2 * s) * P R z (W.erase i) ≤ P R z W := by
  have hms : s ≤ (m : ℝ) * s := le_mul_of_one_le_left hs (Nat.one_le_cast.mpr hm)
  have hq : 0 < 1 - 2 * s := by linarith
  -- Up to m deletions cost at most a factor of two by Bernoulli's inequality.
  have hpow (k : ℕ) (hk : k ≤ m) : (1 : ℝ) / 2 ≤ (1 - 2 * s) ^ k := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (a := -(2 * s)) (by linarith) k)
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs]
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    have step (i : V) (hi : i ∈ W) : (1 - 2 * s) * P R z (W.erase i) ≤ P R z W := by
      let B := W.erase i
      let N := B.filter (R i)
      have hB : B ⊆ D := (erase_subset i W).trans hW
      have smaller (U : Finset V) (hU : U ⊆ B) :=
        ih U (Finset.ssubset_of_subset_of_ssubset hU (erase_ssubset hi)) (hU.trans hB)
      have hN : N ⊆ closedNbr R D i := by
        intro j hj
        exact mem_closedNbr.mpr ⟨hB (mem_filter.mp hj).1, Or.inr (mem_filter.mp hj).2⟩
      have hc := hpow N.card ((card_le_card hN).trans (hdeg i (hW hi)))
      have hp := (smaller (B \ N) sdiff_subset).1
      have hmny := many_deletions (W := B) (f := P R z) hq.le
        (fun U hU => (smaller U hU).2) N
      have hh := (mul_le_mul_of_nonneg_right hc hp.le).trans hmny
      rw [P_erase hsym hi, avoid_eq (Finset.Subset.refl B)]
      change (1 - 2 * s) * P R z B ≤ P R z B - z i * P R z (B \ N)
      linarith only [mul_le_mul_of_nonneg_left hh hs,
        mul_le_mul_of_nonneg_right (hz i (hW hi)) hp.le]
    have hp : 0 < P R z W := by
      rcases W.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · exact (mul_pos hq (ih _ (erase_ssubset hi) ((erase_subset i W).trans hW)).1).trans_le
          (step i hi)
    refine ⟨hp, fun i => ?_⟩
    by_cases hi : i ∈ W
    · exact step i hi
    · rw [erase_eq_of_notMem hi]
      exact mul_le_of_le_one_left hp.le (by linarith)

omit [DecidableEq V] in
/-- The initial chart scores are admissible. Apply with the nonnegative
square root of the test probability bound. -/
theorem initial {m : ℕ} {s : ℝ} (hsym : ∀ i j, R i j → R j i)
    (hm : 0 < m) (hdeg : ∀ i ∈ D, (closedNbr R D i).card ≤ m)
    (hs : 0 ≤ s) (hsmall : 4 * (m : ℝ) * s < 1) :
    Admissible R D (fun _ => s) := by
  refine ⟨fun _ _ => hs, fun W hW => ?_⟩
  exact (initial_bound (z := fun _ => s) hsym hm hdeg hs hsmall (fun _ _ => le_rfl) hW).1

omit [DecidableEq V] in
/-- Initialization at the square root of the uniform test bound. -/
theorem initial_sqrt {m : ℕ} {p : ℝ} (hsym : ∀ i j, R i j → R j i)
    (hm : 0 < m) (hdeg : ∀ i ∈ D, (closedNbr R D i).card ≤ m)
    (hsmall : 4 * (m : ℝ) * Real.sqrt p < 1) :
    Admissible R D (fun _ => Real.sqrt p) :=
  initial hsym hm hdeg (Real.sqrt_nonneg _) hsmall

/-! ## Monotonicity of deletion ratios -/

/-- Along any common deletion order the intermediate factors telescope. -/
private theorem lift_ratio {f : Finset V → ℝ} (hp : ∀ S ⊆ W, 0 < f S)
    (hstep : ∀ A B : Finset V, A ⊆ B → B ⊆ W → ∀ i : V,
      f (A.erase i) / f A ≤ f (B.erase i) / f B)
    (hUW : U ⊆ W) (T : Finset V) :
    f (U \ T) / f U ≤ f (W \ T) / f W := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [sdiff_empty, div_self (hp U hUW).ne', div_self (hp W (Finset.Subset.refl _)).ne',
      le_refl]
  | @insert i T _ ih =>
    have hu := hp (U \ T) (sdiff_subset.trans hUW)
    have hw := hp (W \ T) sdiff_subset
    have hd := hstep _ _ (sdiff_subset_sdiff_left T hUW) sdiff_subset i
    have hm := mul_le_mul hd ih (div_pos hu (hp U hUW)).le
      (div_pos (hp _ ((erase_subset i (W \ T)).trans sdiff_subset)) hw).le
    rw [div_mul_div_cancel₀ hu.ne', div_mul_div_cancel₀ hw.ne'] at hm
    rwa [sdiff_insert, sdiff_insert]

private theorem inverse_ratio (hsym : ∀ i j, R i j → R j i)
    (h : Admissible R D z) (hW : W ⊆ D) (hi : i ∈ W) :
    P R z W / P R z (W.erase i) =
      1 - z i * (P R z ((W.erase i) \ D.filter (R i)) / P R z (W.erase i)) := by
  have hb := (erase_subset i W).trans hW
  rw [P_erase hsym hi, avoid_eq hb, sub_div, div_self (h.2 _ hb).ne', mul_div_assoc]

/-- For any fixed set of deletions the ratio is nondecreasing in the chart subset.
No inclusion hypothesis on the deletion set is needed. -/
theorem ratio_mono (hsym : ∀ i j, R i j → R j i) (h : Admissible R D z)
    (hUW : U ⊆ W) (hWD : W ⊆ D) (T : Finset V) :
    P R z (U \ T) / P R z U ≤ P R z (W \ T) / P R z W := by
  induction W using Finset.strongInductionOn generalizing U T with
  | _ W ih =>
    refine lift_ratio (f := P R z) (h.mono hWD).2 ?_ hUW T
    intro A B hAB hBW i
    have hBD := hBW.trans hWD
    have hAD := hAB.trans hBD
    have ha := h.2 A hAD
    have hb := h.2 B hBD
    by_cases hi : i ∈ B
    · have hBi := (erase_subset i B).trans hBD
      have hb' := h.2 _ hBi
      have hle : P R z B / P R z (B.erase i) ≤ P R z A / P R z (A.erase i) := by
        rw [inverse_ratio hsym h hBD hi]
        have hz := h.1 i (hBD hi)
        by_cases hj : i ∈ A
        · rw [inverse_ratio hsym h hAD hj]
          have hs := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hi) hBW
          have hr := ih _ hs (erase_subset_erase i hAB) hBi (D.filter (R i))
          exact sub_le_sub_left (mul_le_mul_of_nonneg_left hr hz) _
        · rw [erase_eq_of_notMem hj, div_self ha.ne']
          exact sub_le_self _ (mul_nonneg hz
            (div_pos (h.2 _ (sdiff_subset.trans hBi)) hb').le)
      simpa only [one_div_div] using one_div_le_one_div_of_le (div_pos hb hb') hle
    · rw [erase_eq_of_notMem hi, erase_eq_of_notMem (notMem_mono hAB hi),
        div_self ha.ne', div_self hb.ne']

/-! ## Clique replacements -/

/-- The coefficient of a vertex in the normalized clique condition.
It depends only on the scores outside the clique. -/
def coeff (R : V → V → Prop) (D K : Finset V) (z : V → ℝ) (i : V) : ℝ :=
  P R z ((D \ K).filter (fun j => ¬ R i j)) / P R z (D \ K)

theorem coeff_pos_of_compl (h : Admissible R (D \ K) z) (i : V) : 0 < coeff R D K z i :=
  div_pos (h.2 _ (filter_subset _ _)) (h.2 _ (Finset.Subset.refl _))

theorem coeff_pos (h : Admissible R D z) (i : V) : 0 < coeff R D K z i :=
  coeff_pos_of_compl (h.mono sdiff_subset) i

theorem coeff_mono (hsym : ∀ i j, R i j → R j i) (h : Admissible R (D \ K) z)
    (hW : W ⊆ D) (i : V) : coeff R W K z i ≤ coeff R D K z i := by
  unfold coeff
  rw [avoid_eq (sdiff_subset.trans hW), avoid_eq (show D \ K ⊆ D from sdiff_subset)]
  exact ratio_mono hsym h (sdiff_subset_sdiff_left K hW) (Finset.Subset.refl _) _

/-- The affine expansion of the polynomial on a clique and its complement. -/
theorem P_clique_union (hsym : ∀ i j, R i j → R j i) (hc : Clique R K)
    (hd : Disjoint K W) :
    P R z (K ∪ W) = P R z W - ∑ i ∈ K, z i * P R z (W.filter (fun j => ¬ R i j)) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
    obtain ⟨hiW, hd'⟩ := disjoint_insert_left.mp hd
    have hc' : Clique R K :=
      fun a ha b hb => hc a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    have he : K.filter (fun j => ¬ R i j) = ∅ := by
      refine filter_eq_empty_iff.mpr fun j hj hn => hn ?_
      exact hc i (mem_insert_self ..) j (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    rw [insert_union, P_insert hsym (notMem_union.mpr ⟨hi, hiW⟩), filter_union, he,
      empty_union, ih hc' hd', sum_insert hi, sub_sub, add_comm]

/-- The normalized expansion on each subset, after any change supported on the clique. -/
theorem P_clique (hsym : ∀ i j, R i j → R j i) (h : Admissible R (D \ K) z)
    (hc : Clique R K) (hfix : ∀ i ∈ D, i ∉ K → z' i = z i) (hW : W ⊆ D) :
    P R z' W = P R z (W \ K) * (1 - ∑ i ∈ W ∩ K, coeff R W K z i * z' i) := by
  have hc' : Clique R (W ∩ K) :=
    fun i hi j hj => hc i (mem_inter.mp hi).2 j (mem_inter.mp hj).2
  have hsplit := P_clique_union (z := z') hsym hc' (disjoint_sdiff_inter W K).symm
  rw [union_comm, sdiff_union_inter] at hsplit
  have he (i : V) (hi : i ∈ W \ K) : z' i = z i :=
    hfix i (hW (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2
  rw [hsplit, P_congr he, mul_sub, mul_one, mul_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  unfold coeff
  rw [P_congr (fun j hj => he j (mem_filter.mp hj).1), ← mul_assoc,
    mul_div_cancel₀ _ (h.2 _ (sdiff_subset_sdiff_left K hW)).ne', mul_comm]

/-- The sharp clique criterion requires admissibility only on the complement.
The original scores on the clique can be arbitrary. -/
theorem clique_iff_of_compl (hsym : ∀ i j, R i j → R j i) (h : Admissible R (D \ K) z)
    (hK : K ⊆ D) (hc : Clique R K) (hnn : ∀ i ∈ K, 0 ≤ z' i)
    (hfix : ∀ i ∈ D, i ∉ K → z' i = z i) :
    Admissible R D z' ↔ ∑ i ∈ K, coeff R D K z i * z' i < 1 := by
  constructor
  · intro h'
    have hp := h'.2 D (Finset.Subset.refl D)
    rw [P_clique hsym h hc hfix (Finset.Subset.refl D), inter_eq_right.mpr hK,
      mul_pos_iff_of_pos_left (h.2 _ (Finset.Subset.refl _)), sub_pos] at hp
    exact hp
  · intro hsum
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases hiK : i ∈ K
      · exact hnn i hiK
      · rw [hfix i hi hiK]
        exact h.1 i (mem_sdiff.mpr ⟨hi, hiK⟩)
    · intro W hW
      rw [P_clique hsym h hc hfix hW, mul_pos_iff_of_pos_left (h.2 _ (sdiff_subset_sdiff_left K hW)),
        sub_pos]
      calc
        ∑ i ∈ W ∩ K, coeff R W K z i * z' i
            ≤ ∑ i ∈ W ∩ K, coeff R D K z i * z' i :=
          sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (coeff_mono hsym h hW i) (hnn i (mem_inter.mp hi).2)
        _ ≤ ∑ i ∈ K, coeff R D K z i * z' i :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun i hi _ =>
            mul_nonneg (coeff_pos_of_compl h i).le (hnn i hi)
        _ < 1 := hsum

/-- Condition (4.5). Given nonnegative replacement scores on a clique, the
single strict inequality on the whole chart is necessary and sufficient. -/
theorem clique_iff (hsym : ∀ i j, R i j → R j i) (h : Admissible R D z)
    (hK : K ⊆ D) (hc : Clique R K) (hnn : ∀ i ∈ K, 0 ≤ z' i)
    (hfix : ∀ i ∈ D, i ∉ K → z' i = z i) :
    Admissible R D z' ↔ ∑ i ∈ K, coeff R D K z i * z' i < 1 :=
  clique_iff_of_compl hsym (h.mono sdiff_subset) hK hc hnn hfix

/-- A single family of strictly positive coefficients works simultaneously
for every nonnegative choice of replacement scores on the clique. -/
theorem exists_coeff (hsym : ∀ i j, R i j → R j i) (h : Admissible R D z)
    (hK : K ⊆ D) (hc : Clique R K) :
    ∃ c : V → ℝ, (∀ i ∈ K, 0 < c i) ∧
      ∀ z' : V → ℝ, (∀ i ∈ K, 0 ≤ z' i) → (∀ i ∈ D, i ∉ K → z' i = z i) →
        (Admissible R D z' ↔ ∑ i ∈ K, c i * z' i < 1) :=
  ⟨coeff R D K z, fun i _ => coeff_pos h i, fun _ => clique_iff hsym h hK hc⟩

theorem clique_lt_one (hsym : ∀ i j, R i j → R j i) (h : Admissible R D z)
    (hK : K ⊆ D) (hc : Clique R K) :
    ∑ i ∈ K, coeff R D K z i * z i < 1 :=
  (clique_iff hsym h hK hc (h.mono hK).1 (fun _ _ _ => rfl)).mp h

/-! ## Exposing one variable -/

/-- The normalizing denominator for the replacement with multipliers r. -/
def denom (R : V → V → Prop) (D K : Finset V) (z r : V → ℝ) : ℝ :=
  1 - (∑ i ∈ K, coeff R D K z i * z i) + ∑ i ∈ K, coeff R D K z i * z i * r i

/-- Replace the clique scores and keep all other scores unchanged. -/
def update (R : V → V → Prop) (D K : Finset V) (z r : V → ℝ) (i : V) : ℝ :=
  if i ∈ K then z i * r i / denom R D K z r else z i

theorem denom_pos (hsym : ∀ i j, R i j → R j i) (h : Admissible R D z)
    (hK : K ⊆ D) (hc : Clique R K) (hr : ∀ i ∈ K, 0 ≤ r i) :
    0 < denom R D K z r := by
  refine add_pos_of_pos_of_nonneg (sub_pos.mpr (clique_lt_one hsym h hK hc)) ?_
  exact sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (coeff_pos h i).le (h.1 i (hK hi))) (hr i hi)

/-- The normalized replacement preserves admissibility, even for zero
input scores and zero multipliers. -/
theorem admissible_update (hsym : ∀ i j, R i j → R j i) (h : Admissible R D z)
    (hK : K ⊆ D) (hc : Clique R K) (hr : ∀ i ∈ K, 0 ≤ r i) :
    Admissible R D (update R D K z r) := by
  have hd := denom_pos hsym h hK hc hr
  refine (clique_iff hsym h hK hc ?_ ?_).mpr ?_
  · intro i hi
    rw [update, if_pos hi]
    exact div_nonneg (mul_nonneg (h.1 i (hK hi)) (hr i hi)) hd.le
  · intro i _ hi
    rw [update, if_neg hi]
  · calc
      ∑ i ∈ K, coeff R D K z i * update R D K z r i
          = (∑ i ∈ K, coeff R D K z i * z i * r i) / denom R D K z r := by
        rw [sum_div]
        refine sum_congr rfl fun i hi => ?_
        rw [update, if_pos hi, ← mul_div_assoc, ← mul_assoc]
      _ < 1 := (div_lt_one hd).mpr (lt_add_of_pos_left _
        (sub_pos.mpr (clique_lt_one hsym h hK hc)))

/-- Mean-one multipliers give mean-one denominators. The identity in sums
also holds for an empty set of outcomes. -/
theorem sum_denom {Ω : Type*} (S : Finset Ω) {ρ : Ω → V → ℝ}
    (hr : ∀ i ∈ K, ∑ b ∈ S, ρ b i = (S.card : ℝ)) :
    ∑ b ∈ S, denom R D K z (ρ b) = (S.card : ℝ) := by
  unfold denom
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  have he : (∑ i ∈ K, ∑ b ∈ S, coeff R D K z i * z i * ρ b i) =
      (S.card : ℝ) * ∑ i ∈ K, coeff R D K z i * z i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, hr i hi, mul_comm]
  rw [he, mul_sub, mul_one, sub_add_cancel]

end Weiss.Shearer
