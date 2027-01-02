/- Changed on 1 January 2027, with a weaker hypothesis. The README of this folder lists the changes. -/
import Weiss.Vary.Spec
import Weiss.Vary.Cell
import Weiss.Vary.Readout
import Weiss.Vary.Sweep

/-! # Polynomial selection with varying names

The live set of a chart contains the tests and a common auxiliary block.
Restricting each edge penalty to names live at both ends keeps a uniform
row budget and allows the test names to vary. The common block supplies
the comparison of weights used to control skew corrections. It is free
of test obligations unless an actual test uses one of its names.

We embed the original pool in a larger finite set so that every chart
can be filled to exactly `m` slots, including when the pool has size below
`m`. No added name can pass a test.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Adj Centers SymmMoves ind Tests FinObs Scale)
open FOne.Patch (obs_tests obs_map obs_choose)

universe u v

namespace Weiss
namespace Vary

variable {m Q : ℕ}

private def inc (m : ℕ) : Fin Q ↪ Fin (Q + m) := Fin.castAddEmb m

private def extend (m : ℕ) (A : Tests Q) : Tests (Q + m) :=
  fun i b => ∃ j, inc m j = i ∧ A j b

private theorem at_inc (A : Tests Q) (j : Fin Q) (b : Bool) :
    extend m A (inc m j) b ↔ A j b := by
  simp [extend, (inc m).injective.eq_iff]

private theorem exists_chart (A : Tests Q)
    (ha : (univ.filter (fun i => ∃ b, A i b)).card ≤ m) :
    ∃ R : Chart m (Q + m), R.val = extend m A := by
  let s := (univ.filter (fun i => ∃ b, A i b)).image (inc m)
  have hs : s.card ≤ m := card_image_le.trans ha
  obtain ⟨T, hT, _, hsize⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (by simp)
  let e := (Finset.equivFinOfCardEq hsize).symm
  let p : Fin m ↪ Fin (Q + m) :=
    ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨⟨extend m A, p, ?_⟩, rfl⟩
  rintro i b ⟨j, rfl, hj⟩
  have hi : inc m j ∈ T := hT (mem_image_of_mem (inc m) (mem_filter.mpr
    ⟨mem_univ _, ⟨b, hj⟩⟩))
  exact ⟨e.symm ⟨inc m j, hi⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

private theorem restrict_sum (f : Fin (Q + m) → ℝ)
    (hf : ∀ i, i ∉ Set.range (inc m : Fin Q ↪ Fin (Q + m)) → f i = 0) :
    (∑ i, f i) = ∑ i : Fin Q, f (inc m i) := by
  rw [← sum_image (f := f) (inc m).injective.injOn]
  refine (sum_subset (subset_univ _) fun i _ hi => hf i ?_).symm
  rintro ⟨j, rfl⟩
  exact hi (mem_image_of_mem (inc m) (mem_univ j))

private theorem bit_scale {d k m : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hm : 100 ^ 3840 * d ^ 160 * k ^ 3840 ≤ m) :
    Scale ((100*k)^6) m ((d : ℝ)*(100*k)^24) := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h100 : 100 ≤ 100 * (k : ℝ) := by linarith
  have h1 : (100 * (k : ℝ))^24 ≤ (d : ℝ) * (100*k)^24 :=
    le_mul_of_one_le_left (by positivity) hd'
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ h1
    calc
      (1000000 : ℝ) = 100^3 := by norm_num
      _ ≤ (100 * (k : ℝ))^3 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  · push_cast
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by decide : 6 * 3 ≤ 24)) h1
  · have h : (100 : ℝ) ^ 3840 * (d : ℝ) ^ 160 * (k : ℝ) ^ 3840 ≤ m := by
      exact_mod_cast hm
    rw [mul_pow, ← pow_mul, mul_pow, show 24 * 160 = 3840 by decide,
      ← mul_assoc, mul_comm ((d : ℝ) ^ 160)]
    exact h

end Vary

open Vary

variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
  [MulAction G X]

/-- Polynomial binary selection with varying active names. The agreement relation
uses the original names. Neither the tolerance nor the size threshold depends on `Q`. -/
theorem polynomial_vary_pick (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (ha : Centers G X) (S : Finset G) (d : ℕ) (hs : SymmMoves S)
    (hd : 1 ≤ d) (hcard : S.card ≤ 2 ^ d) :
    ∀ Q m k : ℕ, 1 ≤ k → 100 ^ 3840 * d ^ 160 * k ^ 3840 ≤ m →
      VaryPick (Adj S : X → X → Prop) Q m k := by
  intro Q m k hk hmk A hA hcardA
  let P := (d : ℝ) * (100 * (k : ℝ))^24
  have h : Scale ((100*k)^6) m P := Vary.bit_scale hd hk hmk
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hP : (100 * (k : ℝ))^24 ≤ P := le_mul_of_one_le_left (by positivity) hd'
  have hmove : (S.card : ℝ) ≤ exp P := by
    calc
      (S.card : ℝ) ≤ (2 : ℝ)^d := by exact_mod_cast hcard
      _ ≤ exp 1 ^ d := by gcongr; linarith [Real.add_one_le_exp 1]
      _ = exp d := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ exp P := Real.exp_le_exp.mpr
        (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ (by linarith)))
  obtain ⟨b, hc⟩ := Vary.has_cell_step.{u} (Q + m) h
  obtain ⟨R, hR, hval⟩ := obs_choose
    (obs_map (fun T : Tests Q => fun R : Chart m (Q + m) => R.val = extend m T)
      (obs_tests hA)) (fun x => exists_chart (A x) (hcardA x))
  obtain ⟨B, c, hB, hC, ha', he, hsum⟩ :=
    Vary.read_pick hk hP h hm S hs hmove R hR (Vary.sweep h hm ha S hs hmove hc R hR)
  refine ⟨fun x i => B x (inc m i), fun x i => c x (inc m i),
    fun i => hB _, fun i => hC _, ?_, fun x y hxy i => he x y hxy (inc m i), ?_⟩
  · intro x i hi
    have hv := ha' x (inc m i) hi
    rwa [hval x, at_inc] at hv
  · intro x
    have hv (i : Fin (Q + m)) (hi : i ∉ Set.range (inc m : Fin Q ↪ Fin (Q + m))) :
        ∀ b, ¬(R x) i b := by
      rw [hval x]
      rintro b ⟨j, hj, _⟩
      exact hi ⟨j, hj⟩
    have ht := hsum x
    rw [restrict_sum (fun i => ind (R x i false) + ind (R x i true))
          (by intro i hi; simp [ind, hv i hi]),
        restrict_sum (fun i => ind (B x i)) (by
          intro i hi
          exact if_neg (fun hb => hv i hi _ (ha' x i hb)))] at ht
    simpa only [hval x, at_inc] using ht

end Weiss
