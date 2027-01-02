/- Changed on 1 January 2027, with a weaker hypothesis. The README of this folder lists the changes. -/
import Weiss.Vary.Patch
import Weiss.Vary.Heat
import FOne.Sweep

/-! # Iteration of the patch step using the original dense center maps -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (ind SymmMoves Adj Centers Vec Scale trigger hood)

namespace Weiss.Vary
open FOne (FinObs border denseCenters)
open FOne.Sweep (envelope envelope_insert envelope_cap envelope_full)
universe u v

namespace Sweep

variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [MulAction G X]
    {S : Finset G} {n m L b J₀ : ℕ} {P : ℝ}

/-- Existence of a field with a specified pointwise upper bound. -/
def Attains (n : ℕ) (P : ℝ) (S : Finset G) (A : X → Chart m L) (B : X → ℝ) : Prop :=
  ∃ (U R : X → Vec L) (a : X → X → Vec L), FOne.Field S U R a ∧
    ∀ x, total n P S A U R a x ≤ B x

theorem Attains.mono {A : X → Chart m L} {B C : X → ℝ}
    (h : Attains n P S A B) (hle : ∀ x, B x ≤ C x) : Attains n P S A C := by
  obtain ⟨U, R, a, hf, ht⟩ := h
  exact ⟨U, R, a, hf, fun x => (ht x).trans (hle x)⟩

/-! ## Starting field -/

theorem modes_bound (h : Scale n m P) : 2 * (n : ℝ) + 4 ≤ P / 2 := by
  by_cases hn : (n : ℝ) < 4
  · linarith only [hn, h.large]
  · have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (le_of_not_gt hn) 2
    have hc := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg n)
    linarith only [hc, h.modes, h.large]

omit [MeasurableSpace X] in
theorem initial_bill (h : Scale n m P) (hd : (S.card : ℝ) ≤ Real.exp P)
    (A : X → Chart m L) (x : X) (i : Fin L) :
    bill P (hood S) (fun _ _ => 0) A (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ _ => 0) x i ≤ 2 := by
  by_cases hi : i ∈ (A x).live
  case neg => simp [bill, hi]
  rw [bill, if_pos hi]
  refine le_trans ?_ (FOne.Sweep.initial_bill h hd x ⟨0, by exact_mod_cast h.mpos⟩)
  unfold FOne.bill
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ h.rate_pos.le
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)

theorem initial (h : Scale n m P) (hd : (S.card : ℝ) ≤ Real.exp P)
    (A : X → Chart m L) : Attains n P S A (fun _ => P * m / 2) := by
  refine ⟨fun _ _ => 0, fun _ _ => 1, fun _ _ _ => 0, ?_, ?_⟩
  · exact ⟨fun _ _ _ => (neg_zero).symm, fun _ _ => ⟨le_rfl, Real.pi_pos.le⟩,
      FOne.Patch.obs_const _, FOne.Patch.obs_const _, fun _ _ => FOne.Patch.obs_const _⟩
  · intro x
    unfold total cost
    calc
      _ ≤ 2 * (n : ℝ) * m + 2 * (m : ℝ) * 2 :=
        add_le_add (heat_le n _ _) ((A x).live_sum (by norm_num)
          (initial_bill h hd A x) (by intro i hi; simp [bill, hi]))
      _ ≤ P * m / 2 := by
        linarith only [mul_le_mul_of_nonneg_right (modes_bound h) h.mpos.le]

/-- Finite-set induction builds the field after any chosen set of center
maps. An insertion uses the partial bound to discharge the patch hypothesis. -/
theorem cycle [StandardBorelSpace X] (h : Scale n m P)
    (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hs : SymmMoves S) (hd : (S.card : ℝ) ≤ Real.exp P) (hc : CellStep.{u} n m L P b)
    {A : X → Chart m L} (hA : FinObs A)
    (z : X → Fin J₀ → X) (hz : ∀ i, Measurable (fun x => z x i))
    (F : Finset G) (hf : ∀ x i, Adj F x (z x i))
    (hdense : ∀ x, 4 * (b : ℝ) * (∑ i, ind (border S (fun y => z y i) x)) ≤ J₀)
    {s : ℝ} (hpos : 0 < s) (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P))
    (hbudget : s * J₀ ≤ (m : ℝ) / P)
    (C : ℝ) (hC : C ≤ P * m / 2) (hstart : Attains n P S A (fun _ => C)) :
    Attains n P S A (fun _ => max ((m : ℝ) / P) (C - s * J₀ / 2)) := by
  let p (x : X) (i : Fin J₀) := border S (fun y => z y i) x
  have partialPass (J : Finset (Fin J₀)) :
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

end Sweep

/-- Starting from a constant field, sweep the same dense list of centers
until the cost bound holds at every point simultaneously. -/
theorem sweep {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] {n m L b : ℕ} {P : ℝ} (h : Scale n m P)
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X)
    (S : Finset G) (hs : SymmMoves S) (hd : (S.card : ℝ) ≤ Real.exp P)
    (hc : CellStep.{u} n m L P b)
    (A : X → Chart m L) (hA : FinObs A) :
    ∃ (U R : X → Vec L) (a : X → X → Vec L), FOne.Field S U R a ∧
      ∀ x, total n P S A U R a x ≤ (m : ℝ) / P := by
  obtain ⟨J₀, hL, F, z, hz, hf, hdense⟩ := denseCenters hm ha S hs (4 * b)
  obtain ⟨s, hpos, hsize, hbudget⟩ := FOne.Sweep.step_size h b hL
  have hd' (x : X) : 4 * (b : ℝ) * (∑ i, ind (border S (fun y => z y i) x)) ≤ J₀ := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, border] using hdense x
  have hdec : 0 < s * (J₀ : ℝ) / 2 := by positivity
  exact FOne.Sweep.descend hdec (FOne.Sweep.target_le h) (fun C => Sweep.Attains n P S A (fun _ => C))
    (Sweep.initial h hd A) (Sweep.cycle h hm hs hd hc hA z hz F hf hd' hpos hsize hbudget)

end Weiss.Vary
