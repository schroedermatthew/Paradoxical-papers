import Mathlib.Algebra.BigOperators.Pi
import Paper3.TableCyclic
import Paper3.BoxLinear

/-!
# Paper 3, §5.2–§5.3: Color and cycle elimination and one-sided box monoid membership

Proves `elim_color_and_cycle` (§5.2: removing edge colors and cyclic marks on `ZMod q` with
`Nat.Coprime d q`) and `mem_side_monoid_of_box` (§5.3: deducing `k ∈ D_s` from full-list
equalities and side-`s` deficient-list lower bounds).
-/

noncomputable section
open Classical

namespace Paper3
namespace TableAlgebra

/-! ### §5.2: Removing colors and cyclic marks from a box table -/

/-- **§5.2**: On a visible box `v ≤ w` with colors `Fin (d + 1)` and cyclic marks `ZMod q`
(`Nat.Coprime d q`, `d ≥ 3`), if `f : Fin (d+1) → (β → ℕ) → ZMod q → ℕ` has constant sum `k`
on every injective color list, every full visible tuple summing to `w`, and every block
`t + π i`, then `f c v t` depends only on `v` (for `v ≤ w`). -/
theorem elim_color_and_cycle {β : Type*} {d q k : ℕ} [NeZero q] (hd : 3 ≤ d)
    (hcop : Nat.Coprime d q) (w : β → ℕ)
    (f : Fin (d + 1) → (β → ℕ) → ZMod q → ℕ)
    (hfull : ∀ (C : Fin d → Fin (d + 1)) (V : Fin d → β → ℕ) (t : ZMod q)
      (π : Equiv.Perm (Fin d)),
      Function.Injective C → (∑ i : Fin d, V i) = w →
      ∑ i : Fin d, f (C i) (V i) (t + ((π i).val : ZMod q)) = k) :
    ∀ c₁ c₂ : Fin (d + 1), ∀ v : β → ℕ, v ≤ w → ∀ t₁ t₂ : ZMod q,
      f c₁ v t₁ = f c₂ v t₂ := by
  have hd1 : 1 ≤ d := by omega
  -- Helper full visible tuple `(v, w - v, 0, ..., 0)` of length `d ≥ 3`.
  let Vpair (v : β → ℕ) : Fin d → β → ℕ :=
    fun i => if i.val = 0 then v else if i.val = 1 then w - v else 0
  have hVpair_sum : ∀ v ≤ w, ∑ i : Fin d, Vpair v i = w := fun v hvw => by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsub : ({i0, i1} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
      simp [Vpair, i0, i1, add_tsub_cancel_of_le hvw]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
      have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
      simp [Vpair, h0, h1]
  -- Step 1: Color independence for `v ≤ w`.
  have hcol : ∀ c₁ c₂ : Fin (d + 1), ∀ v ≤ w, ∀ t : ZMod q, f c₁ v t = f c₂ v t := by
    intro c₁ c₂ v hvw t
    obtain ⟨rest, hrest, h1, h2⟩ := exists_other_colors c₁ c₂
    let C₁ := placeFirst hd1 c₁ rest
    let C₂ := placeFirst hd1 c₂ rest
    have hs1 := hfull C₁ (Vpair v) t (Equiv.refl _) (placeFirst_injective hd1 hrest h1) (hVpair_sum v hvw)
    have hs2 := hfull C₂ (Vpair v) t (Equiv.refl _) (placeFirst_injective hd1 hrest h2) (hVpair_sum v hvw)
    let i0 : Fin d := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hs1 hs2
    have hrestEq : (∑ i ∈ Finset.univ.erase i0, f (C₁ i) (Vpair v i) (t + (i.val : ZMod q))) =
        ∑ i ∈ Finset.univ.erase i0, f (C₂ i) (Vpair v i) (t + (i.val : ZMod q)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [C₁, C₂, placeFirst, hne]
    simp only [Equiv.refl_apply] at hs1 hs2
    have h01' : f (C₁ i0) (Vpair v i0) (t + (i0.val : ZMod q)) = f c₁ v t := by
      simp [C₁, placeFirst, Vpair, i0]
    have h02' : f (C₂ i0) (Vpair v i0) (t + (i0.val : ZMod q)) = f c₂ v t := by
      simp [C₂, placeFirst, Vpair, i0]
    rw [h01', hrestEq] at hs1
    rw [h02'] at hs2
    omega
  -- Step 2: Swapping slots `0` (`v`) and `2` (`0`) in `Vpair v` gives `g v t + g 0 (t+1) = g v (t+1) + g 0 t`.
  let c0 : Fin (d + 1) := ⟨0, by omega⟩
  let g (v : β → ℕ) (t : ZMod q) : ℕ := f c0 v t
  let Cstd : Fin d → Fin (d + 1) := fun i => ⟨i.val, by omega⟩
  have hCstd : Function.Injective Cstd := fun i j h => Fin.ext (by simpa [Cstd] using Fin.ext_iff.mp h)
  have hVpair_le : ∀ v ≤ w, ∀ i : Fin d, Vpair v i ≤ w := fun v hvw i => by
    simp only [Vpair]; split_ifs
    · exact hvw
    · exact tsub_le_self
    · exact bot_le
  have hg_sum : ∀ v ≤ w, ∀ t : ZMod q, ∀ π : Equiv.Perm (Fin d),
      ∑ i : Fin d, g (Vpair v i) (t + ((π i).val : ZMod q)) = k := by
    intro v hvw t π
    have h := hfull Cstd (Vpair v) t π hCstd (hVpair_sum v hvw)
    have heq : (∑ i : Fin d, f (Cstd i) (Vpair v i) (t + ((π i).val : ZMod q))) =
        ∑ i : Fin d, g (Vpair v i) (t + ((π i).val : ZMod q)) :=
      Finset.sum_congr rfl fun i _ => hcol (Cstd i) c0 (Vpair v i) (hVpair_le v hvw i) _
    omega
  have hswap : ∀ v ≤ w, ∀ t : ZMod q, g v t + g 0 (t + 1) = g v (t + 1) + g 0 t := by
    intro v hvw t
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let i2 : Fin d := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    -- Permutation `π₁` puts `0` at `i0`, `1` at `i2`, `2` at `i1`.
    -- Permutation `π₂` puts `1` at `i0`, `0` at `i2`, `2` at `i1` (swapping `i0` and `i2`).
    let π₁ : Equiv.Perm (Fin d) := Equiv.swap i1 i2
    let π₂ : Equiv.Perm (Fin d) := (Equiv.swap i0 i2).trans π₁
    have hs1 := hg_sum v hvw t π₁
    have hs2 := hg_sum v hvw t π₂
    let S : Finset (Fin d) := {i0, i2}
    rw [← Finset.sum_sdiff (Finset.subset_univ S)] at hs1 hs2
    have hrest : (∑ i ∈ Finset.univ \ S, g (Vpair v i) (t + ((π₁ i).val : ZMod q))) =
        ∑ i ∈ Finset.univ \ S, g (Vpair v i) (t + ((π₂ i).val : ZMod q)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot := (Finset.mem_sdiff.mp hi).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hpi : π₂ i = π₁ i := by
        simp [π₂, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
      rw [hpi]
    have hS1 : (∑ i ∈ S, g (Vpair v i) (t + ((π₁ i).val : ZMod q))) = g v t + g 0 (t + 1) := by
      simp only [S]
      rw [Finset.sum_insert (by simp [h02]), Finset.sum_singleton]
      have hp0 : π₁ i0 = i0 := Equiv.swap_apply_of_ne_of_ne h01 h02
      have hp2 : π₁ i2 = i1 := Equiv.swap_apply_right i1 i2
      simp [Vpair, hp0, hp2, i0, i1, i2]
    have hS2 : (∑ i ∈ S, g (Vpair v i) (t + ((π₂ i).val : ZMod q))) = g v (t + 1) + g 0 t := by
      simp only [S]
      rw [Finset.sum_insert (by simp [h02]), Finset.sum_singleton]
      have hp0 : π₂ i0 = i1 := by simp [π₂, π₁]
      have hp2 : π₂ i2 = i0 := by
        simp only [π₂, Equiv.trans_apply, Equiv.swap_apply_right]
        exact Equiv.swap_apply_of_ne_of_ne h01 h02
      simp [Vpair, hp0, hp2, i0, i1, i2]
    rw [hS1] at hs1
    rw [hS2, ← hrest] at hs2
    omega
  -- Step 3: `g v t - g 0 t` is independent of `t`, and `b t = g 0 t` is periodic with period `d`.
  have hdiff : ∀ v ≤ w, ∀ t : ZMod q, (g v t : ℤ) - (g 0 t : ℤ) = (g v 0 : ℤ) - (g 0 0 : ℤ) := by
    intro v hvw
    have hstep : ∀ t : ZMod q, (g v (t + 1) : ℤ) - (g 0 (t + 1) : ℤ) = (g v t : ℤ) - (g 0 t : ℤ) := by
      intro t; have := hswap v hvw t; omega
    have hnat : ∀ n : ℕ, (g v (n : ZMod q) : ℤ) - (g 0 (n : ZMod q) : ℤ) = (g v 0 : ℤ) - (g 0 0 : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, hstep, ih]
    intro t
    rw [← ZMod.natCast_zmod_val t]
    exact hnat t.val
  have hb_per : ∀ t : ZMod q, g 0 (t + (d : ZMod q)) = g 0 t := by
    intro t
    have h1 := hg_sum w le_rfl t (Equiv.refl _)
    have h2 := hg_sum w le_rfl (t + 1) (Equiv.refl _)
    -- In `Vpair w`, slot 0 has `w` and all other slots have `0`.
    have hexp (u : ZMod q) : (∑ i : Fin d, g (Vpair w i) (u + (i.val : ZMod q)) : ℤ) =
        ((g w 0 : ℤ) - (g 0 0 : ℤ)) + ∑ i : Fin d, (g 0 (u + (i.val : ZMod q)) : ℤ) := by
      let i0 : Fin d := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin d => (g (Vpair w i) (u + (i.val : ZMod q)) : ℤ)) (Finset.mem_univ i0),
          ← Finset.add_sum_erase Finset.univ (fun i : Fin d => (g 0 (u + (i.val : ZMod q)) : ℤ)) (Finset.mem_univ i0)]
      have hrest : (∑ i ∈ Finset.univ.erase i0, (g (Vpair w i) (u + (i.val : ZMod q)) : ℤ)) =
          ∑ i ∈ Finset.univ.erase i0, (g 0 (u + (i.val : ZMod q)) : ℤ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : Vpair w i = 0 := by simp [Vpair, hne]
        rw [h0]
      rw [hrest]
      simp only [Vpair, i0, ↓reduceIte, Nat.cast_zero, add_zero]
      linarith [hdiff w le_rfl u]
    have hs1 : (∑ i : Fin d, (g 0 (t + (i.val : ZMod q)) : ℤ)) =
        (∑ i : Fin d, (g 0 (t + 1 + (i.val : ZMod q)) : ℤ)) := by
      have e1 := hexp t; have e2 := hexp (t + 1)
      have h1Z : (∑ i : Fin d, (g (Vpair w i) (t + (i.val : ZMod q)) : ℤ)) = (k : ℤ) := by
        exact_mod_cast h1
      have h2Z : (∑ i : Fin d, (g (Vpair w i) (t + 1 + (i.val : ZMod q)) : ℤ)) = (k : ℤ) := by
        exact_mod_cast h2
      linarith
    have hsum1 : (∑ i : Fin d, (g 0 (t + (i.val : ZMod q)) : ℤ)) =
        (g 0 t : ℤ) + ∑ j : Fin (d - 1), (g 0 (t + ((j.val + 1 : ℕ) : ZMod q)) : ℤ) := by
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
    have hsum2 : (∑ i : Fin d, (g 0 (t + 1 + (i.val : ZMod q)) : ℤ)) =
        (∑ j : Fin (d - 1), (g 0 (t + ((j.val + 1 : ℕ) : ZMod q)) : ℤ)) +
        (g 0 (t + (d : ZMod q)) : ℤ) := by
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
  have hb_const := const_of_add_period hcop (g 0) hb_per
  intro c₁ c₂ v hvw t₁ t₂
  rw [hcol c₁ c0 v hvw t₁, hcol c₂ c0 v hvw t₂]
  have hd1' := hdiff v hvw t₁
  have hd2' := hdiff v hvw t₂
  rw [hb_const t₁] at hd1'
  rw [hb_const t₂] at hd2'
  change g v t₁ = g v t₂
  omega


/-! ### Full §5.3 exclusion theorem (used by Lemma 6, Theorem 8, and Corollary 9) -/

/-- Index type for the three visible vector blocks `(a₀, a₁, g)` (§4.1). -/
abbrev VisIdx (n0 n1 ng : ℕ) := Fin n0 ⊕ Fin n1 ⊕ Fin ng

/-- Combined visible total vector `w = (a₀, a₁, g)` (§4.1). -/
def visTotal {n0 n1 ng : ℕ} (a0 : Fin n0 → ℕ) (a1 : Fin n1 → ℕ) (g : Fin ng → ℕ) :
    VisIdx n0 n1 ng → ℕ
  | .inl i => a0 i
  | .inr (.inl i) => a1 i
  | .inr (.inr i) => g i

/-- Admissibility of a visible list `V : Fin d → VisIdx n0 n1 ng → ℕ` on side `s` (§4.1):
exact sum in blocks `a_s` and `g`, and `≤` in block `a_{!s}`. -/
def VisAdmissible {d n0 n1 ng : ℕ} (a0 : Fin n0 → ℕ) (a1 : Fin n1 → ℕ) (g : Fin ng → ℕ)
    (s : Bool) (V : Fin d → VisIdx n0 n1 ng → ℕ) : Prop :=
  (∀ i : Fin ng, ∑ j : Fin d, V j (.inr (.inr i)) = g i) ∧
  match s with
  | false =>
    (∀ i : Fin n0, ∑ j : Fin d, V j (.inl i) = a0 i) ∧
    (∀ i : Fin n1, ∑ j : Fin d, V j (.inr (.inl i)) ≤ a1 i)
  | true =>
    (∀ i : Fin n0, ∑ j : Fin d, V j (.inl i) ≤ a0 i) ∧
    (∀ i : Fin n1, ∑ j : Fin d, V j (.inr (.inl i)) = a1 i)

/-- **§5.3 (one-sided generator exclusion)**: once we have a single function `f(v)` on the visible
box `v ≤ w` with sum `= k` on full lists and `≥ k` on side-`s` admissible lists, then `k ∈ D_s`! -/
theorem mem_side_monoid_of_box {d n0 n1 ng k : ℕ} (hd : 3 ≤ d)
    {a0 : Fin n0 → ℕ} {a1 : Fin n1 → ℕ} {g : Fin ng → ℕ}
    {D0 D1 : AddSubmonoid ℕ} (s : Bool)
    (hd0 : d ∈ D0) (hd1 : d ∈ D1)
    (ha0 : ∀ i, a0 i ∈ D0) (ha1 : ∀ i, a1 i ∈ D1)
    (hg0 : ∀ i, g i ∈ D0) (hg1 : ∀ i, g i ∈ D1)
    (hcomp0 : ∀ x ∈ D0, (d - 1) * x ∈ D1) (hcomp1 : ∀ x ∈ D1, (d - 1) * x ∈ D0)
    (f : (VisIdx n0 n1 ng → ℕ) → ℕ)
    (hfull : ∀ V : Fin d → VisIdx n0 n1 ng → ℕ, (∑ j, V j) = visTotal a0 a1 g → ∑ j, f (V j) = k)
    (hsrc : ∀ V : Fin d → VisIdx n0 n1 ng → ℕ, VisAdmissible a0 a1 g s V → k ≤ ∑ j, f (V j)) :
    k ∈ (if s = false then D0 else D1) := by
  let w := visTotal a0 a1 g
  obtain ⟨hlin, hkEq⟩ := linear_formula_of_box hd w f hfull
  dsimp only at hlin hkEq
  -- Helper: evaluate `(w - e_b, 0, ..., 0)` to test the sign of `π b`.
  have hdrop : ∀ b : VisIdx n0 n1 ng, 0 < w b →
      let V : Fin d → VisIdx n0 n1 ng → ℕ :=
        fun j => if j.val = 0 then w - Pi.single b 1 else 0
      (∑ j : Fin d, (f (V j) : ℤ)) = (k : ℤ) - ((f (Pi.single b 1) : ℤ) - (f 0 : ℤ)) := by
    intro b hwb V
    have hVsum : ∑ j : Fin d, (f (V j) : ℤ) =
        (f (w - Pi.single b 1) : ℤ) + ((d - 1 : ℕ) : ℤ) * (f 0 : ℤ) := by
      let i0 : Fin d := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∑ j ∈ Finset.univ.erase i0, (f (V j) : ℤ) = ((d - 1 : ℕ) : ℤ) * (f 0 : ℤ) := by
        have hc : ∀ j ∈ Finset.univ.erase i0, (f (V j) : ℤ) = (f 0 : ℤ) := fun j hj => by
          have : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [V, this]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [V, i0, hrest]
    have hdiff : (∑ c : VisIdx n0 n1 ng,
        (if 0 < w c then (f (Pi.single c 1) : ℤ) - (f 0 : ℤ) else 0) * (((w - Pi.single b 1 : VisIdx n0 n1 ng → ℕ) c) : ℤ)) =
        (∑ c : VisIdx n0 n1 ng,
          (if 0 < w c then (f (Pi.single c 1) : ℤ) - (f 0 : ℤ) else 0) * (w c : ℤ)) -
        ((f (Pi.single b 1) : ℤ) - (f 0 : ℤ)) := by
      let g1 : VisIdx n0 n1 ng → ℤ := fun c =>
        (if 0 < w c then (f (Pi.single c 1) : ℤ) - (f 0 : ℤ) else 0) * (((w - Pi.single b 1 : VisIdx n0 n1 ng → ℕ) c) : ℤ)
      let g2 : VisIdx n0 n1 ng → ℤ := fun c =>
        (if 0 < w c then (f (Pi.single c 1) : ℤ) - (f 0 : ℤ) else 0) * (w c : ℤ)
      change ∑ c, g1 c = (∑ c, g2 c) - ((f (Pi.single b 1) : ℤ) - (f 0 : ℤ))
      rw [← Finset.add_sum_erase Finset.univ g1 (Finset.mem_univ b),
          ← Finset.add_sum_erase Finset.univ g2 (Finset.mem_univ b)]
      have hrest : (∑ c ∈ Finset.univ.erase b, g1 c) = ∑ c ∈ Finset.univ.erase b, g2 c := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hne : c ≠ b := (Finset.mem_erase.mp hc).1
        simp [g1, g2, Pi.single_eq_of_ne hne]
      rw [hrest]
      simp only [g1, g2, ite_eq_left hwb, Pi.sub_apply, Pi.single_eq_same]
      have hcast : ((w b - 1 : ℕ) : ℤ) = (w b : ℤ) - 1 := by omega
      rw [hcast]; ring
    rw [hVsum, hlin (w - Pi.single b 1) tsub_le_self, hkEq]
    have hdiff' : (∑ c : VisIdx n0 n1 ng,
        (if 0 < w c then (f (Pi.single c 1) : ℤ) - (f 0 : ℤ) else 0) * ((w - Pi.single b 1 : VisIdx n0 n1 ng → ℕ) c : ℤ)) =
        (∑ c : VisIdx n0 n1 ng,
          (if 0 < w c then (f (Pi.single c 1) : ℤ) - (f 0 : ℤ) else 0) * (w c : ℤ)) -
        ((f (Pi.single b 1) : ℤ) - (f 0 : ℤ)) := hdiff
    have hd1 : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
    have hmul : (d : ℤ) * (f 0 : ℤ) = (f 0 : ℤ) + ((d - 1 : ℕ) : ℤ) * (f 0 : ℤ) := by
      rw [← hd1]; ring
    rw [hdiff', hmul]
    ring
  have hsum_drop : ∀ b : VisIdx n0 n1 ng,
      ∑ j : Fin d, (if j.val = 0 then w - Pi.single b 1 else 0) = w - Pi.single b 1 := by
    intro b
    let i0 : Fin d := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∑ j ∈ Finset.univ.erase i0, (if j.val = 0 then w - Pi.single b 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [this]
    simp [i0, hrest]
  -- Apply `mem_monoid_of_box_linear` to `D_s` using the sign tests on `a₀` and `a₁`.
  cases s with
  | false =>
    simp only [↓reduceIte]
    refine mem_monoid_of_box_linear hd w f D0 hd0 hfull ?_ ?_
    · intro b hwb hgt
      rcases b with i0 | i1 | ig
      · exact ha0 i0
      · let b1 : VisIdx n0 n1 ng := Sum.inr (Sum.inl i1)
        let V : Fin d → VisIdx n0 n1 ng → ℕ := fun j => if j.val = 0 then w - Pi.single b1 1 else 0
        have hadm : VisAdmissible a0 a1 g false V := by
          refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
          · have := congrFun (hsum_drop b1) (Sum.inr (Sum.inr i))
            simpa [V, w, visTotal, b1, Finset.sum_apply] using this
          · have := congrFun (hsum_drop b1) (Sum.inl i)
            simpa [V, w, visTotal, b1, Finset.sum_apply] using this
          · have := congrFun (hsum_drop b1) (Sum.inr (Sum.inl i))
            have hle : ((w - Pi.single b1 1 : VisIdx n0 n1 ng → ℕ) (Sum.inr (Sum.inl i))) ≤ a1 i := by
              simp [w, visTotal]
            simpa [V, Finset.sum_apply] using (this.le.trans hle)
        have hle : (k : ℤ) ≤ ∑ j : Fin d, (f (V j) : ℤ) := by exact_mod_cast hsrc V hadm
        have hd' := hdrop b1 hwb
        change (∑ j : Fin d, (f (V j) : ℤ)) = (k : ℤ) - ((f (Pi.single b1 1) : ℤ) - (f 0 : ℤ)) at hd'
        dsimp only [V, b1] at hle hd'
        linarith
      · exact hg0 ig
    · intro b _ _
      rcases b with i0 | i1 | ig
      · simpa [smul_eq_mul, w, visTotal] using D0.nsmul_mem (ha0 i0) (d - 1)
      · exact hcomp1 (a1 i1) (ha1 i1)
      · simpa [smul_eq_mul, w, visTotal] using D0.nsmul_mem (hg0 ig) (d - 1)
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine mem_monoid_of_box_linear hd w f D1 hd1 hfull ?_ ?_
    · intro b hwb hgt
      rcases b with i0 | i1 | ig
      · let b0 : VisIdx n0 n1 ng := Sum.inl i0
        let V : Fin d → VisIdx n0 n1 ng → ℕ := fun j => if j.val = 0 then w - Pi.single b0 1 else 0
        have hadm : VisAdmissible a0 a1 g true V := by
          refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
          · have := congrFun (hsum_drop b0) (Sum.inr (Sum.inr i))
            simpa [V, w, visTotal, b0, Finset.sum_apply] using this
          · have := congrFun (hsum_drop b0) (Sum.inl i)
            have hle : ((w - Pi.single b0 1 : VisIdx n0 n1 ng → ℕ) (Sum.inl i)) ≤ a0 i := by
              simp [w, visTotal]
            simpa [V, Finset.sum_apply] using (this.le.trans hle)
          · have := congrFun (hsum_drop b0) (Sum.inr (Sum.inl i))
            simpa [V, w, visTotal, b0, Finset.sum_apply] using this
        have hle : (k : ℤ) ≤ ∑ j : Fin d, (f (V j) : ℤ) := by exact_mod_cast hsrc V hadm
        have hd' := hdrop b0 hwb
        change (∑ j : Fin d, (f (V j) : ℤ)) = (k : ℤ) - ((f (Pi.single b0 1) : ℤ) - (f 0 : ℤ)) at hd'
        dsimp only [V, b0] at hle hd'
        linarith
      · exact ha1 i1
      · exact hg1 ig
    · intro b _ _
      rcases b with i0 | i1 | ig
      · exact hcomp0 (a0 i0) (ha0 i0)
      · simpa [smul_eq_mul, w, visTotal] using D1.nsmul_mem (ha1 i1) (d - 1)
      · simpa [smul_eq_mul, w, visTotal] using D1.nsmul_mem (hg1 ig) (d - 1)

end TableAlgebra
end Paper3
