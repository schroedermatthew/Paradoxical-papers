import Paper3.ExamplesBasic

/-!
# Paper 3, §10.1: Both `(H, L, P)` residue tables ([Rev34, §§13.14–13.17])

Defines `tableH`, `tableL`, `tableP`, `tableThresh`, and `residueTable`, proves closure under
addition, cofiniteness, the telescoping identity `d * L + 1 = (d - 1)^(2m)`, first nonmultiple,
exact conductor `d * P`, and realization with `M = dℕ₀` or `M = S` (`rev34_residueTable_realized`).
-/

noncomputable section
open Classical

namespace Paper3
namespace Examples

open Theorem1 Words

/-! ### 4. §10.1 Both `(H, L, P)` residue tables (§§13.14–13.17) -/

/-- `H = ∑_{j = 0}^{m - 1} (d - 1)^(2j)` (§10.1). -/
def tableH (d m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (d - 1) ^ (2 * j)

/-- `L = (d - 2) * H` (§10.1). -/
def tableL (d m : ℕ) : ℕ := (d - 2) * tableH d m

/-- `P = (d - 1) * H` (§10.1). -/
def tableP (d m : ℕ) : ℕ := (d - 1) * tableH d m

/-- Threshold `p_r` on the quotient `q = n / d` in residue `r = n % d` for the unmodified
(`variant = false`) and modified (`variant = true`) tables of §10.1. -/
def tableThresh (d m : ℕ) (variant : Bool) (r : ℕ) : ℕ :=
  if r = 0 then 0
  else if r = 1 then tableL d m
  else if variant ∧ (d + 2) / 2 ≤ r then tableP d m - 1
  else tableP d m

theorem tableH_pos {d m : ℕ} (hm : 1 ≤ m) : 1 ≤ tableH d m := by
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : (d - 1) ^ (2 * 0) ≤ tableH d m :=
    Finset.single_le_sum (f := fun j => (d - 1) ^ (2 * j)) (fun _ _ => Nat.zero_le _) h0
  simpa using h1

theorem tableL_le_tableP_sub_one {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) :
    tableL d m ≤ tableP d m - 1 := by
  have hH := tableH_pos (d := d) hm
  unfold tableL tableP
  have hsub : (d - 1) * tableH d m - (d - 2) * tableH d m = tableH d m := by
    rw [← Nat.sub_mul]
    have h1 : d - 1 - (d - 2) = 1 := by omega
    rw [h1, one_mul]
  omega

theorem two_mul_tableL_ge_tableP {d m : ℕ} (hd : 3 ≤ d) :
    tableP d m ≤ 2 * tableL d m := by
  unfold tableL tableP
  have : d - 1 ≤ 2 * (d - 2) := by omega
  calc (d - 1) * tableH d m ≤ (2 * (d - 2)) * tableH d m := Nat.mul_le_mul_right _ this
    _ = 2 * ((d - 2) * tableH d m) := by ring

/-- Exact telescoping identity `d * L + 1 = (d - 1)^(2m)` (§10.1)! -/
theorem d_mul_tableL_add_one {d m : ℕ} (hd : 3 ≤ d) :
    d * tableL d m + 1 = (d - 1) ^ (2 * m) := by
  induction m with
  | zero => simp [tableL, tableH]
  | succ m ih =>
    have hH : tableH d (m + 1) = tableH d m + (d - 1) ^ (2 * m) := Finset.sum_range_succ _ m
    have hL : tableL d (m + 1) = tableL d m + (d - 2) * (d - 1) ^ (2 * m) := by
      unfold tableL; rw [hH, mul_add]
    have hpow : (d - 1) ^ (2 * (m + 1)) = (d - 1) ^ 2 * (d - 1) ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]
    have hd2 : d * (d - 2) + 1 = (d - 1) ^ 2 := by
      zify [show 1 ≤ d by omega, show 2 ≤ d by omega]; ring
    rw [hL, mul_add, hpow]
    calc d * tableL d m + d * ((d - 2) * (d - 1) ^ (2 * m)) + 1
        = (d * tableL d m + 1) + (d * (d - 2)) * (d - 1) ^ (2 * m) := by ring
      _ = (d - 1) ^ (2 * m) + (d * (d - 2)) * (d - 1) ^ (2 * m) := by rw [ih]
      _ = (d * (d - 2) + 1) * (d - 1) ^ (2 * m) := by ring
      _ = (d - 1) ^ 2 * (d - 1) ^ (2 * m) := by rw [hd2]

/-- Both residue tables (§10.1 / [Rev34, §§13.14–13.17]) as additive submonoids of `ℕ`! -/
def residueTable {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (variant : Bool) : AddSubmonoid ℕ where
  carrier := {n | tableThresh d m variant (n % d) ≤ n / d}
  zero_mem' := by simp [tableThresh]
  add_mem' := by
    intro a b ha hb
    change tableThresh d m variant (a % d) ≤ a / d at ha
    change tableThresh d m variant (b % d) ≤ b / d at hb
    change tableThresh d m variant ((a + b) % d) ≤ (a + b) / d
    have hdpos : 0 < d := by omega
    have ha_eq := Nat.div_add_mod a d
    have hb_eq := Nat.div_add_mod b d
    have hra : a % d < d := Nat.mod_lt a hdpos
    have hrb : b % d < d := Nat.mod_lt b hdpos
    have hL_le : ∀ r, r ≠ 0 → tableL d m ≤ tableThresh d m variant r := fun r hr => by
      unfold tableThresh
      have h1 := tableL_le_tableP_sub_one hd hm
      have h2 : tableL d m ≤ tableP d m := by unfold tableL tableP; exact Nat.mul_le_mul_right _ (by omega)
      split_ifs <;> omega
    have hle_P : ∀ r, tableThresh d m variant r ≤ tableP d m := fun r => by
      unfold tableThresh
      have h2 : tableL d m ≤ tableP d m := by unfold tableL tableP; exact Nat.mul_le_mul_right _ (by omega)
      split_ifs <;> omega
    by_cases hza : a % d = 0
    · have hmod : (a + b) % d = b % d := by rw [Nat.add_mod, hza, zero_add, Nat.mod_mod]
      have hdiv : (a + b) / d = a / d + b / d := by
        have h1 : a = d * (a / d) := by omega
        have h2 : (a + b) / d = (d * (a / d) + b) / d := by rw [← h1]
        rw [h2, Nat.mul_add_div hdpos]
      rw [hmod, hdiv]; omega
    · by_cases hzb : b % d = 0
      · have hmod : (a + b) % d = a % d := by rw [Nat.add_mod, hzb, add_zero, Nat.mod_mod]
        have hdiv : (a + b) / d = a / d + b / d := by
          have h1 : b = d * (b / d) := by omega
          have h2 : (a + b) / d = (d * (b / d) + a) / d := by rw [← h1, add_comm]
          rw [h2, Nat.mul_add_div hdpos, add_comm]
        rw [hmod, hdiv]; omega
      · -- Both `a % d ≠ 0` and `b % d ≠ 0`, so `a / d ≥ L` and `b / d ≥ L`, hence `(a + b) / d ≥ 2L ≥ P`!
        have hqa : tableL d m ≤ a / d := (hL_le (a % d) hza).trans ha
        have hqb : tableL d m ≤ b / d := (hL_le (b % d) hzb).trans hb
        have hqab : a / d + b / d ≤ (a + b) / d := by
          have hmul : d * (a / d + b / d) ≤ a + b := by rw [mul_add]; omega
          exact (Nat.le_div_iff_mul_le hdpos).mpr (by linarith)
        have h2L := two_mul_tableL_ge_tableP (m := m) hd
        exact (hle_P ((a + b) % d)).trans (by omega)

theorem residueTable_d_mem {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (variant : Bool) :
    d ∈ residueTable hd hm variant := by
  change tableThresh d m variant (d % d) ≤ d / d
  simp [tableThresh]

theorem residueTable_cofin {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (variant : Bool) :
    IsNumericalSemigroup (residueTable hd hm variant) := by
  refine (Finset.finite_toSet (Finset.range (d * tableP d m))).subset fun n hn => ?_
  simp only [Set.mem_compl_iff, SetLike.mem_coe, residueTable, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_le] at hn
  simp only [Finset.mem_coe, Finset.mem_range]
  have hle_P : tableThresh d m variant (n % d) ≤ tableP d m := by
    unfold tableThresh
    have h2 : tableL d m ≤ tableP d m := by unfold tableL tableP; exact Nat.mul_le_mul_right _ (by omega)
    split_ifs <;> omega
  have hlt : n / d < tableP d m := lt_of_lt_of_le hn hle_P
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n (by omega : 0 < d)
  nlinarith

/-- **§10.1**: Properties of the unmodified residue table (`variant = false`):
1. First nonmultiple is `d * L + 1 = (d - 1)^(2m)`.
2. Exact conductor is `d * P`: `d * P - 1 ∉ table` and every `k ≥ d * P` belongs to `table`. -/
theorem residueTable_unmodified_props {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) :
    let S := residueTable hd hm false
    (d - 1) ^ (2 * m) ∈ S ∧
    (∀ n ∈ S, n < (d - 1) ^ (2 * m) → d ∣ n) ∧
    d * tableP d m - 1 ∉ S ∧
    ∀ k ≥ d * tableP d m, k ∈ S := by
  intro S
  have hfirst_eq := d_mul_tableL_add_one (d := d) (m := m) hd
  have hPpos : 1 ≤ tableP d m := Nat.mul_pos (by omega) (tableH_pos (d := d) hm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hfirst_eq]
    change tableThresh d m false ((d * tableL d m + 1) % d) ≤ (d * tableL d m + 1) / d
    have hmod : (d * tableL d m + 1) % d = 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (d * tableL d m + 1) / d = tableL d m := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hmod, hdiv]; simp [tableThresh]
  · intro n hn hlt
    rw [← hfirst_eq] at hlt
    by_contra hndvd
    have hr0 : n % d ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hL : tableL d m ≤ tableThresh d m false (n % d) := by
      simp only [tableThresh, Bool.false_eq_true, false_and, ↓reduceIte]
      have h2 : tableL d m ≤ tableP d m := by unfold tableL tableP; exact Nat.mul_le_mul_right _ (by omega)
      split_ifs <;> omega
    have hq : tableL d m ≤ n / d := hL.trans hn
    have h1 := Nat.div_add_mod n d
    have h2 : 1 ≤ n % d := Nat.pos_of_ne_zero hr0
    nlinarith
  · intro hmem
    change tableThresh d m false ((d * tableP d m - 1) % d) ≤ (d * tableP d m - 1) / d at hmem
    have hEq : d * tableP d m - 1 = d * (tableP d m - 1) + (d - 1) := by
      have hle : d ≤ d * tableP d m := Nat.le_mul_of_pos_right d hPpos
      rw [Nat.mul_sub, mul_one]; omega
    have hmod : (d * tableP d m - 1) % d = d - 1 := by
      rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (d * tableP d m - 1) / d = tableP d m - 1 := by
      rw [hEq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hmod, hdiv] at hmem
    have hne0 : d - 1 ≠ 0 := by omega
    have hne1 : d - 1 ≠ 1 := by omega
    simp only [tableThresh, hne0, hne1, Bool.false_eq_true, false_and, ↓reduceIte] at hmem
    omega
  · intro k hk
    change tableThresh d m false (k % d) ≤ k / d
    have hq : tableP d m ≤ k / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hle_P : tableThresh d m false (k % d) ≤ tableP d m := by
      unfold tableThresh
      have h2 : tableL d m ≤ tableP d m := by unfold tableL tableP; exact Nat.mul_le_mul_right _ (by omega)
      split_ifs <;> omega
    exact hle_P.trans hq

/-- Realization of BOTH `(H, L, P)` residue tables (`variant = false/true`) as
`C₀ = C₁ = B₀ = B₁ = B = S` with either `M = dℕ₀` or `M = S` (and matching word spectrum
`W = gcd(M)ℕ₀`) on a minimal `d`-regular `(d + 1)`-colored Cantor forest with no invariant probability. -/
theorem rev34_residueTable_realized {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (variant sameClopen : Bool) :
    let S := residueTable hd hm variant
    let M := if sameClopen then S else mulMonoid d
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      wordSpectrum G = {k | setGcd (M : Set ℕ) ∣ k} ∧
      G.clopenSide false = (S : Set ℕ) ∧ G.clopenSide true = (S : Set ℕ) ∧
      G.borelSide false = (S : Set ℕ) ∧ G.borelSide true = (S : Set ℕ) ∧
      G.borelPerfect = (S : Set ℕ) := by
  intro S M
  have hMS : M ≤ S := by
    cases sameClopen
    · rintro n ⟨q, rfl⟩
      simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (residueTable_d_mem hd hm variant) q
    · exact le_rfl
  have hdM : d ∈ M := by
    cases sameClopen; exact d_mem_mulMonoid d; exact residueTable_d_mem hd hm variant
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _, hW⟩ :=
    Theorem1.realize_with hd (admissibleFive_same_S (residueTable_cofin hd hm variant) hdM hMS)
      (fun G => wordSpectrum G = {k | setGcd (M : Set ℕ) ∣ k})
      (fun hm' AF => proposition7 hd hm' hdM AF)
  exact ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo,
    hCP, hW, hCS0, hCS1, hBS0, hBS1, by simpa using hBP⟩

end Examples
end Paper3
