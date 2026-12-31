import PadicSeparation.Cells
import PadicSeparation.BinCost

/-! Lemma 2. The code separates every pair in the Mahler ball. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace PadicSeparation

def entry {h : ℕ} (z : Fin h → ℂ) (F : ℤ[X]) (i : Fin h) :=
  (F.map (Int.castRingHom ℂ)).eval (z i)

theorem code_exists {a : ℝ} {N n h u j : ℕ}
    (hh : 0 < h) (hn : n < 2*h) (hb : 1 ≤ bound a N)
    (hu : 0 < u) (upper : Real.logb 2 (3^n * bound a N) ≤ u)
    (hj : 64 * bound a N ≤ j) :
    ∃ w : ↥(candidates a N n) → Code h u j, Function.Injective w := by
  have pos := zero_lt_one.trans_le hb
  have jp : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  obtain ⟨z,test⟩ := evaluations hh
  let A := ↥(candidates a N n)
  have good (F : A) : F.val ≠ 0 ∧ F.val.natDegree ≤ n ∧ M F.val ≤ bound a N :=
    mem_candidates.mp F.prop
  have info (F : A) := test F.val (good F).1 ((good F).2.1.trans_lt hn)
  have pn (F : A) (i) : 0 < ‖entry z F.val i‖ := by
    have lo : 1 ≤ (∏ i, ‖entry z F.val i‖)^2 := (info F).1
    have nz : (∏ i, ‖entry z F.val i‖) ≠ 0 := by intro e; rw [e] at lo; norm_num at lo
    exact lt_of_le_of_ne (norm_nonneg _) ((prod_ne_zero_iff.mp nz) i (mem_univ _)).symm
  have high (F : A) (i) : Real.logb 2 ‖entry z F.val i‖ ≤ u := by
    have t : ‖entry z F.val i‖ ≤ 3^n*bound a N :=
      ((info F).2.2 i).trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (good F).2.1)
        (good F).2.2 (zero_le_one.trans (M_ge (good F).1)) (by positivity))
    exact (Real.logb_le_logb_of_le (by norm_num) (pn F i) t).trans upper
  choose w eq loc using fun F : A =>
    encode_row (entry z F.val) hu jp (info F).1 (high F)
  have inj : Function.Injective w := by
    intro F G same
    by_contra ne
    have close (i) : ‖entry z F.val i - entry z G.val i‖ * j ≤ 12 * ‖entry z F.val i‖ := by
      obtain ⟨r,b,e⟩ := loc F i
      have s := loc G i
      rw [← same] at s
      obtain ⟨r',b',e'⟩ := s
      have le := square_dist r jp (e.symm.trans e')
      rw [eq] at le
      linarith [(exponent_bound (pn F i)).2]
    have mass : (∏ i, ‖entry z F.val i‖)^2 ≤ (3 * bound a N)^(2*h) := by
      rw [mul_pow]
      exact (info F).2.1.trans (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) ((good F).2.1.trans hn.le))
        (pow_le_pow_left₀ (zero_le_one.trans (M_ge (good F).1)) (good F).2.2 _)
        (pow_nonneg (zero_le_one.trans (M_ge (good F).1)) _) (by positivity))
    have zero := separate hh pos hj mass close
    have nz : F.val - G.val ≠ 0 := sub_ne_zero.mpr fun e => ne (Subtype.ext e)
    have d : (F.val-G.val).natDegree < 2*h :=
      (natDegree_sub_le _ _).trans_lt ((max_le (good F).2.1 (good G).2.1).trans_lt hn)
    have lower := (test _ nz d).1
    simp only [Polynomial.map_sub,eval_sub] at lower
    exact zero.not_ge lower
  exact ⟨w,inj⟩

theorem size_code {α : Type} {S : Finset α} {h u j : ℕ}
    (w : ↥S → Code h u j) (inj : Function.Injective w) :
    S.card ≤ (4*u)^h * (j*j)^h := by
  have t := Fintype.card_le_of_injective _ inj
  have eq : Fintype.card (Code h u j) =
      Fintype.card (Records h u) * (j*j)^h := by
    unfold Code
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod (α := Fin j),Fintype.card_fin]
  rw [eq,Fintype.card_coe] at t
  exact t.trans (Nat.mul_le_mul_right _ (records_card _ _))

theorem count_grid {a : ℝ} {N n h u j : ℕ}
    (hh : 0 < h) (hn : n < 2*h) (hb : 1 ≤ bound a N)
    (hu : 0 < u) (upper : Real.logb 2 (3^n * bound a N) ≤ u)
    (hj : 64 * bound a N ≤ j) :
    (candidates a N n).card ≤ (4*u)^h * (j*j)^h := by
  obtain ⟨w,inj⟩ := code_exists hh hn hb hu upper hj
  exact size_code w inj

theorem lemma2 {a : ℝ} (ha : 0 ≤ a) : ∃ C, 0 ≤ C ∧ FactorCount a C := by
  obtain ⟨C,hc,b⟩ := bin_cost ha
  refine ⟨C,hc,?_⟩
  intro N n dn hn
  apply le_trans _ (b N n dn hn)
  apply Nat.cast_le.mpr
  apply count_grid (by omega) (by omega) (one_bound ha (dn.trans hn)) (by unfold U; omega)
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact Nat.le_ceil _

end PadicSeparation
