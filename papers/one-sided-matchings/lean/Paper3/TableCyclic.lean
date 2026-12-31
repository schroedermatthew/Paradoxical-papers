import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# Paper 3, §3.4 & §5.1: Cyclic periodicity and level-sum forcing

Pure finite-table algebra:
- `cyclic_dvd_of_table` (§3.4): constant block sum `k` on a cycle of length `q` coprime to `d`
  forces `d ∣ k`.
- `level_sums_force_eq` and `entrywise_eq_of_sums` (§5.1): alternating level inequalities of
  depth `m` with `k < (d - 1)^(2m - 1)` force `X₀ = Y₀ = k` and entrywise equality `x₀ = y₀`.
-/

noncomputable section
open Classical

namespace Paper3
namespace TableAlgebra

/-! ### Helper: periodic function on `ZMod q` with period `d` coprime to `q` is constant -/

theorem const_of_add_period {d q : ℕ} [NeZero q] (hcop : Nat.Coprime d q)
    {α : Type*} (b : ZMod q → α) (hper : ∀ t : ZMod q, b (t + d) = b t) :
    ∀ t : ZMod q, b t = b 0 := by
  have hmul : ∀ n : ℕ, b ((n : ZMod q) * (d : ZMod q)) = b 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hper, ih]
  intro t
  have hu : IsUnit (d : ZMod q) := (ZMod.isUnit_iff_coprime d q).mpr hcop
  obtain ⟨u, huEq⟩ := hu
  let x : ZMod q := t * (u⁻¹ : (ZMod q)ˣ)
  have hx : x * (d : ZMod q) = t := by
    simp only [x, ← huEq, mul_assoc, Units.inv_mul, mul_one]
  have hnat : ((x.val : ℕ) : ZMod q) = x := ZMod.natCast_zmod_val x
  rw [← hx, ← hnat]
  exact hmul x.val

/-! ### Helper: finding `d - 1` distinct colors in `Fin (d + 1)` avoiding two colors `c₁, c₂` -/

theorem exists_other_colors {d : ℕ} (c₁ c₂ : Fin (d + 1)) :
    ∃ rest : Fin (d - 1) → Fin (d + 1),
      Function.Injective rest ∧ (∀ i, rest i ≠ c₁) ∧ (∀ i, rest i ≠ c₂) := by
  let S : Finset (Fin (d + 1)) := (Finset.univ.erase c₁).erase c₂
  have hcard : d - 1 ≤ S.card := by
    have h1 : (Finset.univ.erase c₁).card = d := by simp
    have h2 : S.card ≥ (Finset.univ.erase c₁).card - 1 := Finset.pred_card_le_card_erase
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e := T.equivFinOfCardEq hTcard
  refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), ?_, ?_⟩
  · intro i
    have hmem : (e.symm i).1 ∈ S := hTS (e.symm i).2
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
  · intro i
    have hmem : (e.symm i).1 ∈ S := hTS (e.symm i).2
    exact (Finset.mem_erase.mp hmem).1

/-- Build an injective `Fin d → Fin (d + 1)` putting `c` at `0` and `rest` on `1..d-1`. -/
def placeFirst {d : ℕ} (hd : 1 ≤ d) (c : Fin (d + 1)) (rest : Fin (d - 1) → Fin (d + 1)) :
    Fin d → Fin (d + 1) :=
  fun i => if hi : i.val = 0 then c else rest ⟨i.val - 1, by omega⟩

theorem placeFirst_injective {d : ℕ} (hd : 1 ≤ d) {c : Fin (d + 1)}
    {rest : Fin (d - 1) → Fin (d + 1)} (hrest : Function.Injective rest)
    (hc : ∀ j, rest j ≠ c) : Function.Injective (placeFirst hd c rest) := by
  intro i j hij
  simp only [placeFirst] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (hi.trans hj.symm)
  · exact (hc _ hij.symm).elim
  · exact (hc _ hij).elim
  · have h := Fin.ext_iff.mp (hrest hij)
    simp only at h
    exact Fin.ext (by omega)

/-! ### §3.4: Cyclic table implies `d ∣ k` (Proposition 4) -/

/-- **§3.4**: On a cycle `ZMod q` with `Nat.Coprime d q` (`d ≥ 3`), if `f : Fin (d+1) → ZMod q → ℕ`
sums to `k` on every injective color assignment of every block `t, t+1, ..., t+d-1`, then `d ∣ k`. -/
theorem cyclic_dvd_of_table {d q k : ℕ} [NeZero q] (hd : 3 ≤ d) (hcop : Nat.Coprime d q)
    (f : Fin (d + 1) → ZMod q → ℕ)
    (hsum : ∀ (C : Fin d → Fin (d + 1)) (t : ZMod q),
      Function.Injective C → ∑ i : Fin d, f (C i) (t + (i.val : ZMod q)) = k) :
    d ∣ k := by
  have hd1 : 1 ≤ d := by omega
  -- Step 1: `f c t` is independent of color `c`.
  have hcol : ∀ c₁ c₂ : Fin (d + 1), ∀ t : ZMod q, f c₁ t = f c₂ t := by
    intro c₁ c₂ t
    obtain ⟨rest, hrest, h1, h2⟩ := exists_other_colors c₁ c₂
    let C₁ := placeFirst hd1 c₁ rest
    let C₂ := placeFirst hd1 c₂ rest
    have hs1 := hsum C₁ t (placeFirst_injective hd1 hrest h1)
    have hs2 := hsum C₂ t (placeFirst_injective hd1 hrest h2)
    have hsplit (c : Fin (d + 1)) (C : Fin d → Fin (d + 1)) (h0 : C ⟨0, by omega⟩ = c) :
        (∑ i : Fin d, f (C i) (t + (i.val : ZMod q))) =
          f c t + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, f (C i) (t + (i.val : ZMod q)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩), h0]
      simp
    rw [hsplit c₁ C₁ (by simp [C₁, placeFirst])] at hs1
    rw [hsplit c₂ C₂ (by simp [C₂, placeFirst])] at hs2
    have hrestEq : (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, f (C₁ i) (t + (i.val : ZMod q))) =
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, f (C₂ i) (t + (i.val : ZMod q)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [C₁, C₂, placeFirst, hne]
    omega
  -- Step 2: `b t = f 0 t` satisfies `b (t + d) = b t`, hence is constant.
  let b (t : ZMod q) : ℕ := f ⟨0, by omega⟩ t
  have hb_sum : ∀ t : ZMod q, ∑ i : Fin d, b (t + (i.val : ZMod q)) = k := by
    intro t
    let C : Fin d → Fin (d + 1) := fun i => ⟨i.val, by omega⟩
    have hC : Function.Injective C := fun i j h => Fin.ext (by simpa [C] using Fin.ext_iff.mp h)
    have h := hsum C t hC
    have heq : (∑ i : Fin d, f (C i) (t + (i.val : ZMod q))) =
        ∑ i : Fin d, b (t + (i.val : ZMod q)) :=
      Finset.sum_congr rfl fun i _ => hcol (C i) ⟨0, by omega⟩ _
    omega
  have hper : ∀ t : ZMod q, b (t + (d : ZMod q)) = b t := by
    intro t
    have h1 := hb_sum t
    have h2 := hb_sum (t + 1)
    have hs1 : (∑ i : Fin d, b (t + (i.val : ZMod q))) =
        b t + ∑ j : Fin (d - 1), b (t + ((j.val + 1 : ℕ) : ZMod q)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
      simp only [Nat.cast_zero, add_zero]
      congr 1
      refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
          have : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1' : i₁.val ≠ 0 := fun h => (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
          have h2' : i₂.val ≠ 0 := fun h => (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
          have hval := Fin.ext_iff.mp heq
          simp only at hval
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨j.val + 1, by omega⟩,
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩,
          by ext; simp⟩)
        (fun i hi => by
          have h1' : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h1')])
    have hs2 : (∑ i : Fin d, b (t + 1 + (i.val : ZMod q))) =
        (∑ j : Fin (d - 1), b (t + ((j.val + 1 : ℕ) : ZMod q))) + b (t + (d : ZMod q)) := by
      let last : Fin d := ⟨d - 1, by omega⟩
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
      congr 1
      · refine Finset.sum_bij (fun i hi => ⟨i.val, by
            have : i.val ≠ d - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Fin.ext (by simpa using Fin.ext_iff.mp heq))
          (fun j _ => ⟨⟨j.val, by omega⟩,
            Finset.mem_erase.mpr ⟨by simp [last, Fin.ext_iff]; omega, Finset.mem_univ _⟩,
            by ext; rfl⟩)
          (fun i _ => by push_cast; ring_nf)
      · have hlast : (1 : ZMod q) + ((d - 1 : ℕ) : ZMod q) = (d : ZMod q) := by
          rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
        rw [add_assoc, hlast]
    omega
  have hconst := const_of_add_period hcop b hper
  have h0 := hb_sum 0
  have heq : (∑ i : Fin d, b (0 + (i.val : ZMod q))) = d * b 0 := by
    simp [hconst]
  exact ⟨b 0, by omega⟩

/-! ### §5.1: Forcing equality at the first two interfaces -/

/-- **§5.1**: Given level sums `X : Fin (m + 1) → ℕ` (`X m = 0`, `X 0 ≤ k`) and `Y : Fin m → ℕ`
obeying `(d - 1) * X j + Y j ≥ d * k` and `(d - 1) * Y j + X (j + 1) ≤ d * k` for `j < m`,
if `k < (d - 1)^(2m - 1)` (`d ≥ 3, m ≥ 1`), then `X 0 = k` and `Y 0 = k`. -/
theorem level_sums_force_eq {d m k : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (hk : k < (d - 1) ^ (2 * m - 1))
    (X : ℕ → ℕ) (Y : ℕ → ℕ)
    (hX0 : X 0 ≤ k) (hXm : X m = 0)
    (hlo : ∀ j < m, (d - 1) * X j + Y j ≥ d * k)
    (hhi : ∀ j < m, (d - 1) * Y j + X (j + 1) ≤ d * k) :
    X 0 = k ∧ Y 0 = k := by
  set h := d - 1
  have hh : 2 ≤ h := by omega
  have hdEq : d = h + 1 := by omega
  -- Inductively `X j ≤ k` and `k - X j ≥ h^(2*j) * (k - X 0)` for all `j ≤ m`.
  have hstep : ∀ j < m, X j ≤ k →
      k ≤ Y j ∧ h * (k - X j) ≤ Y j - k ∧
      X (j + 1) ≤ k ∧ h * (Y j - k) ≤ k - X (j + 1) := by
    intro j hj hXj
    have hl := hlo j hj
    have hu := hhi j hj
    rw [hdEq] at hl hu
    have hYj : k ≤ Y j := by nlinarith
    have h1 : h * (k - X j) ≤ Y j - k := by
      have : h * X j + Y j ≥ (h + 1) * k := hl
      zify [hXj, hYj] at this ⊢
      nlinarith
    have hXj1 : X (j + 1) ≤ k := by nlinarith
    have h2 : h * (Y j - k) ≤ k - X (j + 1) := by
      have : h * Y j + X (j + 1) ≤ (h + 1) * k := hu
      zify [hYj, hXj1] at this ⊢
      nlinarith
    exact ⟨hYj, h1, hXj1, h2⟩
  have hXle : ∀ j ≤ m, X j ≤ k := by
    intro j
    induction j with
    | zero => intro _; exact hX0
    | succ j ih =>
      intro hj
      exact (hstep j (by omega) (ih (by omega))).2.2.1
  have hgrow0 : ∀ j ≤ m, h ^ (2 * j) * (k - X 0) ≤ k - X j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hs := hstep j (by omega) (hXle j (by omega))
      have h1 : h * (h * (k - X j)) ≤ k - X (j + 1) :=
        (Nat.mul_le_mul_left h hs.2.1).trans hs.2.2.2
      have h2 : h ^ (2 * (j + 1)) * (k - X 0) = h * (h * (h ^ (2 * j) * (k - X 0))) := by
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, pow_two]; ring
      rw [h2]
      exact (Nat.mul_le_mul_left h (Nat.mul_le_mul_left h (ih (by omega)))).trans h1
  have hgrow1 : ∀ j, 1 ≤ j → j ≤ m → h ^ (2 * (j - 1)) * (k - X 1) ≤ k - X j := by
    intro j hj1
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjm
      rcases eq_or_lt_of_le hj1 with h1 | hgt
      · have hj0 : j = 0 := by omega
        subst hj0; simp
      · have hs := hstep j (by omega) (hXle j (by omega))
        have h1 : h * (h * (k - X j)) ≤ k - X (j + 1) :=
          (Nat.mul_le_mul_left h hs.2.1).trans hs.2.2.2
        have h2 : h ^ (2 * (j + 1 - 1)) * (k - X 1) =
            h * (h * (h ^ (2 * (j - 1)) * (k - X 1))) := by
          rw [show 2 * (j + 1 - 1) = 2 * (j - 1) + 2 by omega, pow_add, pow_two]; ring
        rw [h2]
        exact (Nat.mul_le_mul_left h (Nat.mul_le_mul_left h (ih (by omega) (by omega)))).trans h1
  have hb0 : h ^ (2 * m) * (k - X 0) ≤ k := by
    simpa [hXm] using hgrow0 m le_rfl
  have hX0eq : X 0 = k := by
    by_contra hne
    have hpos : 1 ≤ k - X 0 := by omega
    have hpow : h ^ (2 * m - 1) ≤ h ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    have : h ^ (2 * m - 1) ≤ k := hpow.trans ((Nat.le_mul_of_pos_right _ hpos).trans hb0)
    omega
  have hs0 := hstep 0 (by omega) hX0
  have hb1 : h ^ (2 * (m - 1)) * (h * (Y 0 - k)) ≤ k := by
    have h1 := hgrow1 m hm le_rfl
    rw [hXm, Nat.sub_zero] at h1
    exact (Nat.mul_le_mul_left _ hs0.2.2.2).trans h1
  have hpow1 : h ^ (2 * (m - 1)) * h = h ^ (2 * m - 1) := by
    rw [← pow_succ, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
  rw [← mul_assoc, hpow1] at hb1
  have hY0eq : Y 0 = k := by
    by_contra hne
    have hpos : 1 ≤ Y 0 - k := by have := hs0.1; omega
    have : h ^ (2 * m - 1) ≤ k := (Nat.le_mul_of_pos_right _ hpos).trans hb1
    omega
  exact ⟨hX0eq, hY0eq⟩

/-- **§5.1 (entrywise equality `x₀ = y₀`)**: given `X₀ = Y₀ = k` and the `d` `A₀`-inequalities
`∑_{i ≠ a} x₀(L i) + y₀(L a) ≥ k`, we get `x₀(L a) = y₀(L a)` for every `a : Fin d`. -/
theorem entrywise_eq_of_sums {d k : ℕ} (x0 y0 : Fin d → ℕ)
    (hx : ∑ i : Fin d, x0 i = k) (hy : ∑ i : Fin d, y0 i = k)
    (hA : ∀ a : Fin d, (∑ i ∈ Finset.univ.erase a, x0 i) + y0 a ≥ k) :
    ∀ a : Fin d, x0 a = y0 a := by
  have hle : ∀ a : Fin d, x0 a ≤ y0 a := fun a => by
    have h1 := hA a
    have h2 : (∑ i ∈ Finset.univ.erase a, x0 i) + x0 a = k := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ a), hx]
    omega
  intro a
  by_contra hne
  have hlt : x0 a < y0 a := lt_of_le_of_ne (hle a) hne
  have hsumlt : ∑ i : Fin d, x0 i < ∑ i : Fin d, y0 i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨a, Finset.mem_univ a, hlt⟩
  omega


end TableAlgebra
end Paper3
