import LampSpeed.StripDefs
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! Section 2. Count signed arrays via signs and a multiset of absolute
values with a slack coordinate. Combine covers coordinate by coordinate. -/

open Finset LaurentPolynomial
namespace LampSpeed.Strip

variable {N : Type} [AddCommGroup N] [Module R N] {r : ℕ}

/-- All outputs in an interval from a single module generator. -/
def Line (x : N) (a : ℤ) (m L : ℕ) (z : N) : Prop :=
  ∃ w : ℕ → ℤ, (∑ i ∈ range m, (w i).natAbs) ≤ L ∧
    z = ∑ i ∈ range m, w i • ((T (a + i) : R) • x)

/-- Section 2. One sign for each site and the stars-and-bars count
for the absolute values, with an additional coordinate for unused writes. -/
theorem signed_arrays (m L : ℕ) : ∃ A : Finset (Fin m → ℤ),
    A.card ≤ 2^m * Nat.choose (L+m) m ∧
      ∀ f : Fin m → ℤ, (∑ i, (f i).natAbs) ≤ L → f ∈ A := by
  classical
  let α := Option (Fin m)
  let D := (Fin m → Bool) × Sym α L
  let decode (d : D) (i : Fin m) : ℤ :=
    let n : ℤ := ((Sym.equivNatSum α L d.2).val (some i) : ℕ)
    if d.1 i then n else -n
  refine ⟨univ.image decode, card_image_le.trans ?_, ?_⟩
  · rw [card_univ]
    change Fintype.card ((Fin m → Bool) × Sym (Option (Fin m)) L) ≤ _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
      show m + 1 + L - 1 = L + m by omega, Nat.choose_symm_add]
  · intro f hf
    let counts : α → ℕ := fun o => match o with
      | some i => (f i).natAbs
      | none => L - ∑ i, (f i).natAbs
    let u : α →₀ ℕ := Finsupp.equivFunOnFinite.symm counts
    have hu (i : α) : u i = counts i := by simp [u]
    have hs : u.sum (fun _ => id) = L := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
      simp only [hu, id_eq, counts]
      exact Nat.sub_add_cancel hf
    let d : D := (fun i => decide (0 ≤ f i), (Sym.equivNatSum α L).symm ⟨u, hs⟩)
    refine mem_image.mpr ⟨d, mem_univ _, ?_⟩
    funext i
    simp only [decode, d, Equiv.apply_symm_apply, hu, counts, decide_eq_true_eq]
    split <;> omega

theorem free_line (x : N) (a : ℤ) (m L : ℕ) :
    ∃ A : Finset N, A.card ≤ 2^m * Nat.choose (L+m) m ∧ ∀ z, Line x a m L z → z ∈ A := by
  classical
  obtain ⟨A, hA, cover⟩ := signed_arrays m L
  let out (f : Fin m → ℤ) := ∑ i, f i • ((T (a + (i.val : ℤ)) : R) • x)
  refine ⟨A.image out, card_image_le.trans hA, ?_⟩
  rintro _ ⟨w,h,rfl⟩
  exact mem_image.mpr ⟨fun i => w i, cover _ (by rwa [sum_range] at h),
    Fin.sum_univ_eq_sum_range (fun i => w i • ((T (a + i) : R) • x)) m⟩

/-- Combining r single-generator bounds does not require that the generators
be independent. The sum bound on all coefficients bounds each summand. -/
theorem combine_lines (gen : Fin r → N) (a : ℤ) (m L n : ℕ)
    (hc : ∀ j, ∃ A : Finset N, A.card ≤ n ∧ ∀ z, Line (gen j) a m L z → z ∈ A) :
    ∃ B : Finset N, B.card ≤ n^r ∧ ∀ z, Written gen a m L z → z ∈ B := by
  classical
  choose A hA cov using hc
  let out (b : ∀ j, ↥(A j)) := ∑ j, (b j).val
  refine ⟨univ.image out, card_image_le.trans ?_, ?_⟩
  · rw [card_univ, Fintype.card_pi]
    simp only [Fintype.card_coe]
    simpa using prod_le_prod (s := univ) (fun j _ => hA j)
  · rintro _ ⟨w,h,rfl⟩
    rw [sum_comm]
    have hline (j : Fin r) : (∑ i ∈ range m, w i j • ((T (a + i) : R) • gen j)) ∈ A j := by
      refine cov j _ ⟨fun i => w i j, le_trans (sum_le_sum fun i _ => ?_) h, rfl⟩
      exact single_le_sum (f := fun l => (w i l).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact mem_image.mpr ⟨fun j => ⟨_, hline j⟩, mem_univ _, rfl⟩

theorem free_cover (gen : Fin r → N) (a : ℤ) (m L : ℕ) :
    ∃ A : Finset N, A.card ≤ (2^m * Nat.choose (L+m) m)^r ∧
      ∀ z, Written gen a m L z → z ∈ A :=
  combine_lines gen a m L _ fun j => free_line (gen j) a m L

end LampSpeed.Strip
