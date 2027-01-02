/- Changed on 1 January 2027, with a weaker hypothesis. The README of this folder lists the changes. -/
import FOne.Patch
import FOne.Menu
import FOne.Heat

/-! # Sweeping through a dense list of centers

One pass uses every center map once. At a given point we charge all border
terms separately from the decrease above the trigger. This gives a bound
for every partial pass and a uniform improvement for every complete pass.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

universe u v

namespace FOne
namespace Sweep

variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [MulAction G X]
    {S : Finset G} {n m b L : ℕ} {P : ℝ}

/-- Existence of a field with a specified pointwise upper bound. -/
def Attains (n : ℕ) (P : ℝ) (S : Finset G) (A : X → Tests m) (B : X → ℝ) : Prop :=
  ∃ (U R : X → Vec m) (a : X → X → Vec m), Field S U R a ∧
    ∀ x, total n P S A U R a x ≤ B x

theorem Attains.mono {A : X → Tests m} {B C : X → ℝ}
    (h : Attains n P S A B) (hle : ∀ x, B x ≤ C x) : Attains n P S A C := by
  obtain ⟨U, R, a, hf, ht⟩ := h
  exact ⟨U, R, a, hf, fun x => (ht x).trans (hle x)⟩

/-! ## Starting field -/

theorem modes_bound (h : Scale n m P) : 2 * (n : ℝ) + 2 ≤ P / 2 := by
  by_cases hn : (n : ℝ) < 4
  · linarith only [hn, h.large]
  · have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (le_of_not_gt hn) 2
    have hc := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg n)
    linarith only [hc, h.modes, h.large]

omit [MeasurableSpace X] in
theorem initial_bill (h : Scale n m P) (hd : (S.card : ℝ) ≤ Real.exp P) (x : X) (i : Fin m) :
    bill P (hood S) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ _ => 0) x i ≤ 2 := by
  have hr : P ≤ rate P := le_self_pow₀ h.one (by decide : 8 ≠ 0)
  have hr' : 0 < rate P := h.pos.trans_le hr
  have hcard : ((hood S x).card : ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr card_image_le).trans hd
  have he : ((hood S x).card : ℝ) * Real.exp (-rate P) ≤ 1 := by
    calc
      _ ≤ Real.exp P * Real.exp (-rate P) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = Real.exp (P + -rate P) := (Real.exp_add _ _).symm
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hr])
  have hc := (div_le_one hr').mpr (he.trans (h.one.trans hr))
  simp only [bill, zero_mul, zero_add, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_sub, mul_neg, mul_one, sum_const, nsmul_eq_mul]
  linarith only [hc]

theorem initial (h : Scale n m P) (hd : (S.card : ℝ) ≤ Real.exp P)
    (A : X → Tests m) : Attains n P S A (fun _ => P * m / 2) := by
  refine ⟨fun _ _ => 0, fun _ _ => 1, fun _ _ _ => 0, ?_, ?_⟩
  · exact ⟨fun _ _ _ => (neg_zero).symm, fun _ _ => ⟨le_rfl, Real.pi_pos.le⟩,
      Patch.obs_const _, Patch.obs_const _, fun _ _ => Patch.obs_const _⟩
  · intro x
    unfold total cost
    calc
      _ ≤ 2 * (n : ℝ) * m + ∑ _i : Fin m, (2 : ℝ) :=
        add_le_add (heat_le n _ _) (sum_le_sum fun i _ => initial_bill h hd x i)
      _ ≤ P * m / 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right (modes_bound h) h.mpos.le]

theorem target_le (h : Scale n m P) : (m : ℝ) / P ≤ P * m / 2 := by
  have hP : 2 ≤ P := by linarith only [h.large]
  exact (div_le_self h.mpos.le h.one).trans
    (by linarith only [mul_le_mul_of_nonneg_right hP h.mpos.le])

theorem trigger_eq (h : Scale n m P) : trigger P m = (m : ℝ) / P / 4 := by
  unfold trigger
  have hp := h.pos
  field_simp

/-- Divide the patch allowance by the length of the pass. -/
theorem step_size (h : Scale n m P) (b : ℕ) (hL : 0 < L) :
    ∃ s : ℝ, 0 < s ∧ s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P) ∧
      s * L ≤ (m : ℝ) / P := by
  let s := (m : ℝ) / (100 * P * ((b : ℝ) + 1) * L)
  have hp := h.pos
  have hm := h.mpos
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hs : 0 < s := by unfold s; positivity
  have he : s * ((b : ℝ) + 1) * L = (m : ℝ) / (100 * P) := by
    unfold s
    field_simp
  refine ⟨s, hs, (le_mul_of_one_le_right (by positivity) hl).trans_eq he, ?_⟩
  calc
    _ ≤ s * ((b : ℝ) + 1) * L :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs.le
        (le_add_of_nonneg_left (Nat.cast_nonneg _))) (Nat.cast_nonneg L)
    _ = _ := he
    _ ≤ _ := div_le_div_of_nonneg_left hm.le hp (by linarith only [hp])

/-! ## Scalar bound for a partial pass -/

section Envelope
variable {C s : ℝ} {p : Fin L → Prop}

/-- The trigger can interrupt the decrease. All border charges are retained,
even those incurred before the last interruption. -/
def envelope (T C s : ℝ) (b : ℕ) (p : Fin L → Prop) (J : Finset (Fin L)) : ℝ :=
  max T (C - 3 * s * J.card / 4) + s * ((b : ℝ) * ∑ i ∈ J, ind (p i))

theorem ind_nonneg (q : Prop) : 0 ≤ ind q := by
  unfold ind
  split <;> norm_num

theorem envelope_insert (hs : 0 < s) (b : ℕ) (p : Fin L → Prop)
    (T C : ℝ) {J : Finset (Fin L)} {i : Fin L} (hi : i ∉ J) :
    max (envelope T C s b p J) T - s * levy b (p i) + s / 4 ≤
      envelope T C s b p (insert i J) := by
  have hsum : 0 ≤ ∑ j ∈ J, ind (p j) := sum_nonneg fun j _ => ind_nonneg _
  have ht : T ≤ envelope T C s b p J :=
    le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)
  rw [max_eq_left ht]
  simp only [envelope, levy, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, sum_insert hi]
  have hsub : max T (C - 3 * s * J.card / 4) - 3 * s / 4 ≤
      max T (C - 3 * s * ((J.card : ℝ) + 1) / 4) := by
    rw [← max_sub_sub_right]
    exact max_le_max (sub_le_self _ (by positivity)) (by linarith)
  linarith only [hsub]

theorem charge_le (hs : 0 < s)
    (hd : 4 * (b : ℝ) * (∑ i, ind (p i)) ≤ L) (J : Finset (Fin L)) :
    s * ((b : ℝ) * ∑ i ∈ J, ind (p i)) ≤ s * L / 4 := by
  have hsum : ∑ i ∈ J, ind (p i) ≤ ∑ i, ind (p i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ind_nonneg _)
  have hsub := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg b : 0 ≤ (b : ℝ))
  have he : (b : ℝ) * ∑ i ∈ J, ind (p i) ≤ (L : ℝ) / 4 := by linarith only [hd, hsub]
  linarith only [mul_le_mul_of_nonneg_left he hs.le]

theorem envelope_cap (h : Scale n m P) (hs : 0 < s) (hbudget : s * L ≤ (m : ℝ) / P)
    (hd : 4 * (b : ℝ) * (∑ i, ind (p i)) ≤ L) (hC : C ≤ P * m / 2)
    (J : Finset (Fin L)) : envelope (trigger P m) C s b p J ≤ P * m := by
  have hp := h.pos
  have hT : trigger P m ≤ P * m / 2 := by
    rw [trigger_eq h]
    exact (div_le_self (by positivity) (by norm_num)).trans (target_le h)
  have hmax := max_le hT ((sub_le_self C
    (show 0 ≤ 3 * s * J.card / 4 by positivity)).trans hC)
  unfold envelope
  linarith only [hmax, charge_le hs hd J, hbudget, target_le h,
    show 0 ≤ P * (m : ℝ) by positivity]

theorem envelope_full (h : Scale n m P) (hs : 0 < s) (hbudget : s * L ≤ (m : ℝ) / P)
    (hd : 4 * (b : ℝ) * (∑ i, ind (p i)) ≤ L) (C : ℝ) :
    envelope (trigger P m) C s b p univ ≤ max ((m : ℝ) / P) (C - s * L / 2) := by
  have hc := charge_le hs hd univ
  rw [envelope, card_univ, Fintype.card_fin, ← max_add_add_right, trigger_eq h]
  apply max_le_max
  · linarith only [hc, hbudget, show 0 ≤ s * (L : ℝ) by positivity]
  · linarith only [hc]

end Envelope

/-! ## One pass and its iteration -/

/-- Finite-set induction builds the field after any chosen set of center
maps. An insertion uses the partial bound to discharge the patch hypothesis. -/
theorem cycle [StandardBorelSpace X] (h : Scale n m P)
    (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hs : SymmMoves S) (hd : (S.card : ℝ) ≤ Real.exp P) (hc : CellStep.{u} n m P b)
    {A : X → Tests m} (hA : ∀ i b, MeasurableSet {x | A x i b})
    (z : X → Fin L → X) (hz : ∀ i, Measurable (fun x => z x i))
    (F : Finset G) (hf : ∀ x i, Adj F x (z x i))
    (hdense : ∀ x, 4 * (b : ℝ) * (∑ i, ind (border S (fun y => z y i) x)) ≤ L)
    {s : ℝ} (hpos : 0 < s) (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P))
    (hbudget : s * L ≤ (m : ℝ) / P)
    (C : ℝ) (hC : C ≤ P * m / 2) (hstart : Attains n P S A (fun _ => C)) :
    Attains n P S A (fun _ => max ((m : ℝ) / P) (C - s * L / 2)) := by
  let p (x : X) (i : Fin L) := border S (fun y => z y i) x
  have partialPass (J : Finset (Fin L)) :
      Attains n P S A (fun x => envelope (trigger P m) C s b (p x) J) := by
    induction J using Finset.induction_on with
    | empty =>
      apply hstart.mono
      intro x
      simp [envelope]
    | @insert i J hi ih =>
      obtain ⟨U, R, a, hfield, hprev⟩ := ih
      have hcap (x : X) : total n P S A U R a x ≤ P * m :=
        (hprev x).trans (envelope_cap h hpos hbudget (hdense x) hC J)
      obtain ⟨U', R', a', hfield', hnext⟩ :=
        patch hm S hs hd hc A hA (fun x => z x i) (hz i) F (fun x => hf x i)
          U R a hfield hcap s hpos hsize
      refine ⟨U', R', a', hfield', fun x => ?_⟩
      refine (hnext x).trans (le_trans ?_ (envelope_insert hpos b (p x) (trigger P m) C hi))
      exact add_le_add (sub_le_sub (max_le_max (hprev x) le_rfl) le_rfl) le_rfl
  exact (partialPass univ).mono fun x => envelope_full h hpos hbudget (hdense x) C

/-- A fixed positive decrease above the target reaches it in finitely many passes. -/
theorem descend {cap target d : ℝ} (hd : 0 < d) (ht : target ≤ cap)
    (Q : ℝ → Prop) (h₀ : Q cap)
    (step : ∀ C, C ≤ cap → Q C → Q (max target (C - d))) : Q target := by
  have iter (k : ℕ) : Q (max target (cap - (k : ℝ) * d)) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right ht] using h₀
    | succ k ih =>
      have hc : max target (cap - (k : ℝ) * d) ≤ cap :=
        max_le ht (sub_le_self _ (by positivity))
      have hk := step _ hc ih
      rw [← max_sub_sub_right, ← max_assoc, max_eq_left (sub_le_self target hd.le)] at hk
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact hk
  obtain ⟨k, hk⟩ := exists_nat_ge ((cap - target) / d)
  have hstop : cap - (k : ℝ) * d ≤ target := by
    linarith only [(div_le_iff₀ hd).mp hk]
  simpa only [max_eq_left hstop] using iter k

end Sweep

/-- Starting from a constant field, sweep the same dense list of centers
until the cost bound holds at every point simultaneously. -/
theorem sweep {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] {n m b : ℕ} {P : ℝ} (h : Scale n m P)
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X)
    (S : Finset G) (hs : SymmMoves S) (hd : (S.card : ℝ) ≤ Real.exp P)
    (hc : CellStep.{u} n m P b)
    (A : X → Tests m) (hA : ∀ i b, MeasurableSet {x | A x i b}) :
    ∃ (U R : X → Vec m) (a : X → X → Vec m), FOne.Field S U R a ∧
      ∀ x, total n P S A U R a x ≤ (m : ℝ) / P := by
  obtain ⟨L, hL, F, z, hz, hf, hdense⟩ := denseCenters hm ha S hs (4 * b)
  obtain ⟨s, hpos, hsize, hbudget⟩ := Sweep.step_size h b hL
  have hd' (x : X) : 4 * (b : ℝ) * (∑ i, ind (border S (fun y => z y i) x)) ≤ L := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, border] using hdense x
  have hdec : 0 < s * (L : ℝ) / 2 := by positivity
  exact Sweep.descend hdec (Sweep.target_le h) (fun C => Sweep.Attains n P S A (fun _ => C))
    (Sweep.initial h hd A) (Sweep.cycle h hm hs hd hc hA z hz F hf hd' hpos hsize hbudget)

end FOne
