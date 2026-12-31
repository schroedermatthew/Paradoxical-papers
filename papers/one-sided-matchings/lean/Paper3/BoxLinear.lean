import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# Paper 3, §5.3 & §8.2: Linear formula on a box and exact-box monoid membership

Proves `linear_formula_of_box`, `mem_monoid_of_box_linear`, and `monoid_of_exact_box`
(the single-block exact-sum calculation used in §§5.3, 8.2, and 9.2).
-/

noncomputable section
open Classical

namespace Paper3
namespace TableAlgebra

/-! ### §5.3: Box additivity, linear formula, sign constraints, and generator membership -/

/-- For a box `{v : β → ℕ | v ≤ w}`, if `f : (β → ℕ) → ℕ` has constant sum `k` on every
`d`-tuple (`d ≥ 3`) summing to `w`, then `f v = f 0 + ∑ b, π b * v b` (in `ℤ`) for all `v ≤ w`,
and `k = d * f 0 + ∑ b, π b * w b`. -/
theorem linear_formula_of_box {β : Type*} [Fintype β] [DecidableEq β] {d k : ℕ} (hd : 3 ≤ d)
    (w : β → ℕ) (f : (β → ℕ) → ℕ)
    (hfull : ∀ F : Fin d → β → ℕ, (∑ i : Fin d, F i) = w → ∑ i : Fin d, f (F i) = k) :
    let t : ℤ := (f 0 : ℤ)
    let π : β → ℤ := fun b => if 0 < w b then (f (Pi.single b 1) : ℤ) - t else 0
    (∀ v : β → ℕ, v ≤ w → (f v : ℤ) = t + ∑ b : β, π b * (v b : ℤ)) ∧
    (k : ℤ) = (d : ℤ) * t + ∑ b : β, π b * (w b : ℤ) := by
  intro t π
  -- Step 1: Box additivity `f u + f v = f (u + v) + f 0` whenever `u + v ≤ w`.
  have hadd : ∀ u v : β → ℕ, u + v ≤ w → f u + f v = f (u + v) + f 0 := by
    intro u v huv
    let rem : β → ℕ := w - (u + v)
    have hrem : u + v + rem = w := add_tsub_cancel_of_le huv
    let F1 : Fin d → β → ℕ := fun i =>
      if i.val = 0 then u else if i.val = 1 then v else if i.val = 2 then rem else 0
    let F2 : Fin d → β → ℕ := fun i =>
      if i.val = 0 then u + v else if i.val = 1 then 0 else if i.val = 2 then rem else 0
    have hsum3 (a b c : β → ℕ) :
        (∑ i : Fin d, if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0) =
          a + b + c := by
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      let i2 : Fin d := ⟨2, by omega⟩
      have hsub : ({i0, i1, i2} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
        have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
            Finset.sum_singleton]
        simp [i0, i1, i2, add_assoc]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h => hi.2.1 (Fin.ext h)
        have h2 : i.val ≠ 2 := fun h => hi.2.2 (Fin.ext h)
        simp [h0, h1, h2]
    have hs1 := hfull F1 (by simpa [F1, hrem] using hsum3 u v rem)
    have hs2 := hfull F2 (by simpa [F2, hrem, add_zero] using hsum3 (u + v) 0 rem)
    have hfsum (a b c : β → ℕ) :
        (∑ i : Fin d, f (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0)) =
          f a + f b + f c + (d - 3) * f 0 := by
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      let i2 : Fin d := ⟨2, by omega⟩
      let S : Finset (Fin d) := {i0, i1, i2}
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS : (∑ i ∈ S, f (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0)) =
          f a + f b + f c := by
        simp only [S]
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
            Finset.sum_singleton]
        simp [i0, i1, i2, add_assoc]
      have hrest : (∑ i ∈ Finset.univ \ S,
          f (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0)) =
          (d - 3) * f 0 := by
        have hconst : ∀ i ∈ Finset.univ \ S,
            f (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0) = f 0 := by
          intro i hi
          have hnot := (Finset.mem_sdiff.mp hi).2
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h0 : i.val ≠ 0 := fun h => hnot.1 (Fin.ext h)
          have h1 : i.val ≠ 1 := fun h => hnot.2.1 (Fin.ext h)
          have h2 : i.val ≠ 2 := fun h => hnot.2.2 (Fin.ext h)
          simp [h0, h1, h2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hScard : S.card = 3 := by
          simp only [S]
          rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
              Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
      rw [hS, hrest]; ring
    have he1 := hfsum u v rem
    have he2 := hfsum (u + v) 0 rem
    simp only [F1] at hs1
    simp only [F2] at hs2
    omega
  -- Step 2: Induct on `n = ∑ b, v b` to prove `f v = t + ∑ b, π b * v b`.
  have hlin : ∀ n : ℕ, ∀ v : β → ℕ, v ≤ w → (∑ b : β, v b) = n →
      (f v : ℤ) = t + ∑ b : β, π b * (v b : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro v _ hsum
      have hv0 : v = 0 := by
        funext b
        have hle := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        simp only [Pi.zero_apply]
        omega
      subst hv0; simp [t]
    | succ n ih =>
      intro v hvw hsum
      have hex : ∃ b : β, 0 < v b := by
        by_contra hall
        push Not at hall
        have : ∑ b : β, v b = 0 := Finset.sum_eq_zero fun b _ => Nat.eq_zero_of_le_zero (hall b)
        omega
      obtain ⟨b0, hb0⟩ := hex
      have hwb0 : 0 < w b0 := lt_of_lt_of_le hb0 (hvw b0)
      let e0 : β → ℕ := Pi.single b0 1
      let v' : β → ℕ := Function.update v b0 (v b0 - 1)
      have hv_eq : v' + e0 = v := by
        funext b
        by_cases hb : b = b0
        · subst hb; simp [v', e0]; omega
        · simp [v', e0, hb]
      have hv'_le : v' ≤ w := fun b => by
        by_cases hb : b = b0
        · subst hb; simp only [v', Function.update_self]; exact (Nat.sub_le _ _).trans (hvw b)
        · simp only [v', Function.update_of_ne hb]; exact hvw b
      have hv'_sum : ∑ b : β, v' b = n := by
        have h1 : (∑ b : β, v' b) + (∑ b : β, e0 b) = ∑ b : β, v b := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => congrFun hv_eq b
        have he0_sum : ∑ b : β, e0 b = 1 := by simp [e0]
        omega
      have hstep := hadd v' e0 (hv_eq.le.trans hvw)
      rw [hv_eq] at hstep
      have hstepZ : (f v : ℤ) = (f v' : ℤ) + ((f e0 : ℤ) - t) := by
        have : (f v' : ℤ) + (f e0 : ℤ) = (f v : ℤ) + (f 0 : ℤ) := by exact_mod_cast hstep
        simp only [t]; linarith
      rw [hstepZ, ih v' hv'_le hv'_sum]
      have hπ0 : (f e0 : ℤ) - t = π b0 := by simp [π, e0, hwb0]
      rw [hπ0]
      have hdiff : (∑ b : β, π b * (v b : ℤ)) = (∑ b : β, π b * (v' b : ℤ)) + π b0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun b => π b * (v b : ℤ)) (Finset.mem_univ b0),
            ← Finset.add_sum_erase Finset.univ (fun b => π b * (v' b : ℤ)) (Finset.mem_univ b0)]
        have hrest : (∑ b ∈ Finset.univ.erase b0, π b * (v b : ℤ)) =
            ∑ b ∈ Finset.univ.erase b0, π b * (v' b : ℤ) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hne : b ≠ b0 := (Finset.mem_erase.mp hb).1
          simp [v', hne]
        rw [hrest]
        simp only [v', Function.update_self]
        have hcast : ((v b0 - 1 : ℕ) : ℤ) = (v b0 : ℤ) - 1 := by omega
        rw [hcast]; ring
      rw [hdiff]; ring
  have hformula : ∀ v : β → ℕ, v ≤ w → (f v : ℤ) = t + ∑ b : β, π b * (v b : ℤ) :=
    fun v hvw => hlin (∑ b, v b) v hvw rfl
  refine ⟨hformula, ?_⟩
  -- Step 3: Evaluate on the full list `(w, 0, ..., 0)`.
  let Fw : Fin d → β → ℕ := fun i => if i.val = 0 then w else 0
  have hFw_sum : ∑ i : Fin d, Fw i = w := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), Fw i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [Fw, this]
    simp [Fw, hrest]
  have hfk := hfull Fw hFw_sum
  have hfk_eval : ∑ i : Fin d, f (Fw i) = f w + (d - 1) * f 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), f (Fw i) = (d - 1) * f 0 := by
      have hc : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), f (Fw i) = f 0 := fun i hi => by
        have : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [Fw, this]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp [Fw, hrest]
  rw [hfk_eval] at hfk
  have hfkZ : (k : ℤ) = (f w : ℤ) + ((d - 1 : ℕ) : ℤ) * t := by
    have : (f w : ℤ) + ((d - 1 : ℕ) : ℤ) * (f 0 : ℤ) = (k : ℤ) := by exact_mod_cast hfk
    simp only [t]; linarith
  rw [hfkZ, hformula w le_rfl]
  have hd1 : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
  have h1 : (d : ℤ) * t = t + ((d - 1 : ℕ) : ℤ) * t := by rw [← hd1]; ring
  linarith

/-- **§5.3 (corner rearrangement)**: given the linear formula from `linear_formula_of_box`,
if every coordinate `b` with `π b > 0` has `w b ∈ D` and every coordinate `b` with `π b < 0`
has `(d - 1) * w b ∈ D` (with `d ∈ D`), then `k ∈ D`! -/
theorem mem_monoid_of_box_linear {β : Type*} [Fintype β] [DecidableEq β] {d k : ℕ} (hd : 3 ≤ d)
    (w : β → ℕ) (f : (β → ℕ) → ℕ) (D : AddSubmonoid ℕ) (hdD : d ∈ D)
    (hfull : ∀ F : Fin d → β → ℕ, (∑ i : Fin d, F i) = w → ∑ i : Fin d, f (F i) = k)
    (hpos : ∀ b : β, 0 < w b → (f 0 : ℤ) < (f (Pi.single b 1) : ℤ) → w b ∈ D)
    (hneg : ∀ b : β, 0 < w b → (f (Pi.single b 1) : ℤ) < (f 0 : ℤ) → (d - 1) * w b ∈ D) :
    k ∈ D := by
  obtain ⟨hlin, hkEq⟩ := linear_formula_of_box hd w f hfull
  let t : ℤ := (f 0 : ℤ)
  let π : β → ℤ := fun b => if 0 < w b then (f (Pi.single b 1) : ℤ) - t else 0
  let vneg : β → ℕ := fun b => if π b < 0 then w b else 0
  have hvneg_le : vneg ≤ w := fun b => by simp only [vneg]; split_ifs <;> omega
  have hcorner := hlin vneg hvneg_le
  -- Nonnegativity `0 ≤ f vneg` gives `J ≤ t`.
  let J : ℕ := ∑ b : β, if π b < 0 then (π b).natAbs * w b else 0
  let P : ℕ := ∑ b : β, if 0 < π b then (π b).natAbs * w b else 0
  have hJ_int : (J : ℤ) = -(∑ b : β, if π b < 0 then π b * (w b : ℤ) else 0) := by
    simp only [J]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hlt
    · rw [abs_of_neg hlt]; ring
    · simp
  have hP_int : (P : ℤ) = ∑ b : β, if 0 < π b then π b * (w b : ℤ) else 0 := by
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hgt
    · rw [abs_of_pos hgt]
    · simp
  have hcorner_eq : (∑ b : β, π b * (vneg b : ℤ)) = -(J : ℤ) := by
    rw [hJ_int, neg_neg]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hlt : π b < 0 <;> simp [vneg, hlt]
  have hJ_le_t : J ≤ f 0 := by
    have h0 : (0 : ℤ) ≤ (f vneg : ℤ) := Int.natCast_nonneg _
    change (f vneg : ℤ) = t + ∑ b : β, π b * (vneg b : ℤ) at hcorner
    rw [hcorner, hcorner_eq] at h0
    have : (J : ℤ) ≤ (f 0 : ℤ) := by simp only [t] at h0; linarith
    exact_mod_cast this
  have hsum_split : (∑ b : β, π b * (w b : ℤ)) = (P : ℤ) - (J : ℤ) := by
    rw [hP_int, hJ_int, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy (π b) 0 with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [heq]
    · simp [hgt, not_lt.mpr hgt.le]
  have hk_nat : k = d * (f 0 - J) + P + (d - 1) * J := by
    have hkZ : (k : ℤ) = (d : ℤ) * ((f 0 - J : ℕ) : ℤ) + (P : ℤ) + ((d - 1 : ℕ) : ℤ) * (J : ℤ) := by
      rw [hkEq, hsum_split]
      have hsub : ((f 0 - J : ℕ) : ℤ) = t - (J : ℤ) := by simp only [t]; omega
      have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      rw [hsub, hd1]; ring
    exact_mod_cast hkZ
  rw [hk_nat]
  have h1 : d * (f 0 - J) ∈ D := by
    simpa [smul_eq_mul, mul_comm] using D.nsmul_mem hdD (f 0 - J)
  have h2 : P ∈ D := by
    refine D.sum_mem fun b _ => ?_
    split_ifs with hgt
    · have hwb : 0 < w b := by
        by_contra h0; simp [π, h0] at hgt
      have hlt : (f 0 : ℤ) < (f (Pi.single b 1) : ℤ) := by
        simp only [π, ite_eq_left hwb, t] at hgt; linarith
      simpa [smul_eq_mul] using D.nsmul_mem (hpos b hwb hlt) (π b).natAbs
    · exact D.zero_mem
  have h3 : (d - 1) * J ∈ D := by
    rw [Finset.mul_sum]
    refine D.sum_mem fun b _ => ?_
    split_ifs with hlt
    · have hwb : 0 < w b := by
        by_contra h0; simp [π, h0] at hlt
      have hlt' : (f (Pi.single b 1) : ℤ) < (f 0 : ℤ) := by
        simp only [π, ite_eq_left hwb, t] at hlt; linarith
      have heq : (d - 1) * ((π b).natAbs * w b) = (π b).natAbs * ((d - 1) * w b) := by ring
      rw [heq]
      simpa [smul_eq_mul] using D.nsmul_mem (hneg b hwb hlt') (π b).natAbs
    · simp [D.zero_mem]
  exact D.add_mem (D.add_mem h1 h2) h3

/-- **§5.3 (last paragraph) / §8.2 / §9.2**: Single-block exact-sum equations force `k` into
the additive submonoid generated by `d` and the entries of `g`. -/
theorem monoid_of_exact_box {β : Type*} [Fintype β] [DecidableEq β] {d k : ℕ} (hd : 3 ≤ d)
    (g : β → ℕ) (f : (β → ℕ) → ℕ)
    (hfull : ∀ F : Fin d → β → ℕ, (∑ i : Fin d, F i) = g → ∑ i : Fin d, f (F i) = k) :
    k ∈ AddSubmonoid.closure (insert d (Set.range g)) := by
  let D := AddSubmonoid.closure (insert d (Set.range g))
  have hdD : d ∈ D := AddSubmonoid.subset_closure (Set.mem_insert d _)
  have hgD : ∀ b : β, g b ∈ D := fun b =>
    AddSubmonoid.subset_closure (Set.mem_insert_of_mem d ⟨b, rfl⟩)
  exact mem_monoid_of_box_linear hd g f D hdD hfull
    (fun b _ _ => hgD b)
    (fun b _ _ => by simpa [smul_eq_mul] using D.nsmul_mem (hgD b) (d - 1))


end TableAlgebra
end Paper3
