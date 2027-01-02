import Weiss.Vary.Penalty
import Weiss.Vary.Bill
import Weiss.Vary.Heat

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec moment levy Skew Cell rate_pos)

namespace Weiss.Vary

/-! # Compact minimization with dormant coordinates

In addition to folding and trimming the unused edge corrections, reset every
inactive radius. Only the active coordinates have coercive exponential bills.
-/

namespace CompactPenalty

variable {V : Type*} {n m L b : ℕ} {P s t : ℝ} {N : V → Finset V}
  {ext : V → Vec L} {bd : V → Prop} {A : V → Chart m L}
  {u r : V → Vec L} {a : V → V → Vec L} {d : V → ℝ}

private def folded (u : V → Vec L) (x : V) (i : Fin L) : ℝ :=
  arccos (cos (u x i))

private def reset (A : V → Chart m L) (r : V → Vec L) (x : V) (i : Fin L) : ℝ :=
  if i ∈ (A x).live then r x i else 0

private def trim (N : V → Finset V) (A : V → Chart m L) (a : V → V → Vec L)
    (x y : V) (i : Fin L) : ℝ :=
  if i ∈ (A x).live ∧ y ∈ thin N A i x then a x y i else 0

private theorem trim_skew (hc : Cell P N ext bd) (A : V → Chart m L) (ha : Skew a) :
    Skew (trim N A a) := by
  intro x y i
  have hs (p q : V) (h : i ∈ (A p).live ∧ q ∈ thin N A i p) :
      i ∈ (A q).live ∧ p ∈ thin N A i q :=
    ⟨(mem_filter.mp h.2).2.mp h.1, (thin_cell hc A i).symm p q h.2⟩
  by_cases h : i ∈ (A x).live ∧ y ∈ thin N A i x
  · simp only [trim, if_pos h, if_pos (hs x y h), ha x y i]
  · simp only [trim, if_neg h, if_neg (mt (hs y x) h), neg_zero]

/-- Heat is unchanged, and each exponential on an edge can only decrease. -/
private theorem cost_fold_trim (hP : 0 < P) (n : ℕ) (N : V → Finset V)
    (ext : V → Vec L) (A : V → Chart m L) (u r : V → Vec L) (a : V → V → Vec L)
    (x : V) :
    cost n P N ext A (folded u) (reset A r) (trim N A a) x ≤ cost n P N ext A u r a x := by
  unfold cost
  have hf : heat n (A x) (folded u x) = heat n (A x) (u x) := heat_fold n (A x) (u x)
  rw [hf]
  refine add_le_add_right (sum_le_sum fun i _ => ?_) _
  by_cases hi : i ∈ (A x).live
  case neg => simp [bill, hi]
  simp only [bill, if_pos hi, FOne.bill, reset]
  refine add_le_add_right (div_le_div_of_nonneg_right
    (add_le_add_right (sum_le_sum fun y hy => ?_) _) (rate_pos hP).le) _
  rw [trim, if_pos ⟨hi, hy⟩]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (add_le_add_left (sq_le_sq.mpr (FOne.fold_abs (u x i) (u y i))) _) _)
    (rate_pos hP).le)

/-- A separate bound at each vertex avoids taking a maximum over the cell. -/
private def bound (s : ℝ) (bd : V → Prop) (b : ℕ) (d : V → ℝ) (x : V) : ℝ :=
  |d x| + s / 4 + s * |levy b (bd x)|

private theorem cost_le_bound [Fintype V] (hs : 0 < s) (ht : t ∈ Set.Icc 0 s)
    (hp : penalty n P N ext bd A b d s t u r a ≤ 0) (x : V) :
    cost n P N ext A u r a x ≤ bound s bd b d x := by
  let e := excess n P N ext bd A b d t u r a
  have hc : (max (e x) 0) ^ 3 ≤ (s / 4) ^ 3 := by
    calc
      _ ≤ ∑ y, (max (e y) 0) ^ 3 :=
        single_le_sum (f := fun y => (max (e y) 0) ^ 3)
          (fun y _ => pow_nonneg (le_max_right _ _) _) (mem_univ x)
      _ ≤ s ^ 2 / 64 * t := sub_nonpos.mp hp
      _ ≤ s ^ 2 / 64 * s := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = _ := by ring
  have he : e x ≤ s / 4 :=
    (le_max_left _ _).trans (le_of_pow_le_pow_left₀ (by decide) (by positivity) hc)
  have hl : -(t * levy b (bd x)) ≤ s * |levy b (bd x)| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  unfold e excess at he
  unfold bound
  linarith only [he, hl, le_abs_self (d x)]

private abbrev Point (V : Type*) (L : ℕ) :=
  ℝ × (V → Vec L) × (V → Vec L) × (V → V → Vec L)

/-- A product interval for time, angles, radii, and skew entries, cut by
the skew equations and the original Dirichlet data. -/
private def region (s : ℝ) (bd : V → Prop) (w : V → Vec L) (D : V → ℝ) :
    Set (Point V L) :=
  Set.Icc
    (0, (fun _ _ => 0), (fun x _ => -D x), (fun x y _ => -max (D x) (D y)))
    (s, (fun _ _ => π), (fun x _ => D x), (fun x y _ => max (D x) (D y))) ∩
  {p | Skew p.2.2.2 ∧ ∀ x, bd x → p.2.1 x = w x}

private theorem compact_region (s : ℝ) (bd : V → Prop) (w : V → Vec L) (D : V → ℝ) :
    IsCompact (region s bd w D) := by
  refine isCompact_Icc.inter_right ?_
  simp only [Skew, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)

variable [Fintype V]

private def objective (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec L)
    (bd : V → Prop) (A : V → Chart m L) (b : ℕ) (d : V → ℝ) (s : ℝ) (p : Point V L) : ℝ :=
  penalty n P N ext bd A b d s p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem continuous_objective :
    Continuous (objective n P N ext bd A b d s) := by
  unfold objective penalty excess cost heat moment bill FOne.bill
  simp only [← sum_filter]
  fun_prop

/-- On the nonpositive sublevel, folding and trimming give a point of the
compact region with no larger objective. The boundary values are `w`. -/
private theorem representative {w : V → Vec L} (hs : 0 < s) (hP : 0 < P)
    (hc : Cell P N ext bd) (hw : ∀ x i, 0 ≤ w x i ∧ w x i ≤ π)
    (ht : t ∈ Set.Icc 0 s) (hu : ∀ x, bd x → u x = w x) (ha : Skew a)
    (hp : penalty n P N ext bd A b d s t u r a ≤ 0) :
    ∃ p ∈ region s bd w (bound s bd b d),
      objective n P N ext bd A b d s p ≤ penalty n P N ext bd A b d s t u r a := by
  let D := bound s bd b d
  have hbill (x : V) (i : Fin L) : bill P N ext A u r a x i ≤ D x :=
    (bill_le_cost hc hP ha n A u r x i).trans (cost_le_bound hs ht hp x)
  have hD (x : V) (i : Fin L) : 0 ≤ D x :=
    (bill_nonneg hc hP ha A u r x i).trans (hbill x i)
  have hr (x : V) (i : Fin L) : -D x ≤ reset A r x i ∧ reset A r x i ≤ D x := by
    apply abs_le.mp
    by_cases hi : i ∈ (A x).live
    · rw [reset, if_pos hi]
      exact ((thin_cell hc A i).abs_r_le hP ha u r x i).trans
        (by simpa only [bill, if_pos hi] using hbill x i)
    · simpa only [reset, if_neg hi, abs_zero] using hD x i
  have hsk (x y : V) (i : Fin L) :
      -max (D x) (D y) ≤ trim N A a x y i ∧ trim N A a x y i ≤ max (D x) (D y) := by
    apply abs_le.mp
    by_cases hy : i ∈ (A x).live ∧ y ∈ thin N A i x
    · rw [trim, if_pos hy]
      have hi := (mem_filter.mp hy.2).2.mp hy.1
      refine ((thin_cell hc A i).abs_skew_le hP ha u r hy.2 i).trans ?_
      simpa only [bill, if_pos hy.1, if_pos hi] using max_le_max (hbill x i) (hbill y i)
    · rw [trim, if_neg hy, abs_zero]
      exact le_max_of_le_left (hD x i)
  refine ⟨(t, folded u, reset A r, trim N A a), ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, trim_skew hc A ha, ?_⟩
    · exact ⟨ht.1, fun x i => arccos_nonneg _, fun x i => (hr x i).1,
        fun x y i => (hsk x y i).1⟩
    · exact ⟨ht.2, fun x i => arccos_le_pi _, fun x i => (hr x i).2,
        fun x y i => (hsk x y i).2⟩
    · intro x hx
      funext i
      change arccos (cos (u x i)) = w x i
      rw [hu x hx, arccos_cos (hw x i).1 (hw x i).2]
  · unfold objective penalty
    refine sub_le_sub_right (sum_le_sum fun x _ => ?_) _
    apply pow_le_pow_left₀ (le_max_right _ _)
    apply max_le_max_right
    unfold excess
    exact add_le_add_left (sub_le_sub_right (cost_fold_trim hP n N ext A u r a x) _) _

end CompactPenalty

open CompactPenalty in
/-- The finite cell penalty has a global minimum among skew competitors
with the prescribed boundary data. A minimizer can be chosen with all
angles in `[0, π]` and penalty at most zero. -/
theorem penalty_min {V : Type*} [Fintype V] {n m L b : ℕ} {P s : ℝ}
    {N : V → Finset V} {ext : V → Vec L} {bd : V → Prop} {A : V → Chart m L}
    {u r : V → Vec L} {a : V → V → Vec L} {d : V → ℝ}
    (hs : 0 < s) (hP : 0 < P) (hc : Cell P N ext bd)
    (ha : Skew a) (hu : ∀ x i, 0 ≤ u x i ∧ u x i ≤ Real.pi)
    (hd : ∀ x, cost n P N ext A u r a x ≤ d x) :
    ∃ (t : ℝ) (u' r' : V → Vec L) (a' : V → V → Vec L),
      Optimal n P N ext bd A b d s t u' r' a' ∧
      (∀ x, bd x → u' x = u x) ∧ (∀ x i, 0 ≤ u' x i ∧ u' x i ≤ Real.pi) ∧
      penalty n P N ext bd A b d s t u' r' a' ≤ 0 := by
  have initial : penalty n P N ext bd A b d s 0 u r a ≤ 0 := by
    have hz (x : V) : max (excess n P N ext bd A b d 0 u r a x) 0 = 0 := by
      apply max_eq_right
      simpa only [excess, zero_mul, add_zero, sub_nonpos] using hd x
    simp [penalty, hz]
  obtain ⟨p₀, hp₀, h₀⟩ := representative hs hP hc hu ⟨le_rfl, hs.le⟩
    (fun _ _ => rfl) ha initial
  have hf : Continuous (objective n P N ext bd A b d s) := continuous_objective
  obtain ⟨⟨t, u', r', a'⟩, hmem, hmin⟩ :=
    (compact_region s bd u (bound s bd b d)).exists_isMinOn ⟨p₀, hp₀⟩ hf.continuousOn
  have best := isMinOn_iff.mp hmin
  have hn : penalty n P N ext bd A b d s t u' r' a' ≤ 0 :=
    (best p₀ hp₀).trans (h₀.trans initial)
  rcases hmem with ⟨⟨⟨ht₀, hlo, _⟩, ⟨hts, hhi, _⟩⟩, ha', hbd⟩
  refine ⟨t, u', r', a', ⟨⟨ht₀, hts⟩, ha', ?_⟩, hbd,
    fun x i => ⟨hlo x i, hhi x i⟩, hn⟩
  intro t₁ u₁ r₁ a₁ ht₁ hu₁ ha₁
  rcases le_total 0 (penalty n P N ext bd A b d s t₁ u₁ r₁ a₁) with hpos | hneg
  · exact hn.trans hpos
  · have hfix (x : V) (hx : bd x) : u₁ x = u x := (hu₁ x hx).trans (hbd x hx)
    obtain ⟨q, hq, hcomp⟩ := representative hs hP hc hu ht₁ hfix ha₁ hneg
    exact (best q hq).trans hcomp

end Weiss.Vary
