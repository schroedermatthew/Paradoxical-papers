import PadicSeparation.TestRoots

/-! # §2. Pair the roots of an even test polynomial by conjugation -/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace PadicSeparation.TestRoots

variable {m h : ℕ}

theorem simple (hm : 1 ≤ m) : (P m).roots.Nodup := by
  have z : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact nodup_roots (separable_X_pow_sub_C _ z (by norm_num))

theorem roots_card (m : ℕ) : (P m).roots.card = m :=
  (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (natDegree_X_pow_sub_C _)

theorem equation (hm : 1 ≤ m) {z : ℂ} (mem : z ∈ (P m).roots) : z^m = -2 := by
  have mon : (P m).Monic := monic_X_pow_sub_C _ (by omega)
  have e : (P m).eval z = 0 := (mem_roots mon.ne_zero).mp mem
  rw [eval_P] at e
  exact eq_neg_of_add_eq_zero_left e

theorem root_norm (hm : 1 ≤ m) {z : ℂ} (mem : z ∈ (P m).roots) : ‖z‖ ≤ 2 := by
  by_contra! e
  have t : ‖z‖^m = 2 := by rw [← norm_pow,equation hm mem,norm_neg,Complex.norm_ofNat]
  exact e.not_ge (by simpa [t] using pow_le_pow_right₀ (show 1 ≤ ‖z‖ by linarith) hm)

/-- No point of the real axis is a root for even positive m. -/
theorem not_real (hh : 1 ≤ h) {z : ℂ} (mem : z ∈ (P (2*h)).roots) : z.im ≠ 0 := by
  intro imag
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp (Complex.conj_eq_iff_im.mpr imag)
  have a := equation (by omega) mem
  have b : r^(2*h) = -2 := by exact_mod_cast a
  rw [Nat.mul_comm,pow_mul] at b
  linarith [sq_nonneg (r^h)]

theorem conj_map (F : ℤ[X]) :
    ((F.map (Int.castRingHom ℂ)).map (starRingEnd ℂ)) = F.map (Int.castRingHom ℂ) := by
  rw [Polynomial.map_map,RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]

theorem norm_conj_eval (F : ℤ[X]) (z : ℂ) :
    ‖(F.map (Int.castRingHom ℂ)).eval (conj z)‖ = ‖(F.map (Int.castRingHom ℂ)).eval z‖ := by
  have e := eval_map_apply (p := F.map (Int.castRingHom ℂ)) (starRingEnd ℂ) z
  rw [conj_map] at e
  rw [e,Complex.norm_conj]

def upper (h : ℕ) := (P (2*h)).roots.filter fun z => 0 < z.im

/-- The upper half-plane roots and their conjugates partition the full multiset. -/
theorem halves (hh : 1 ≤ h) :
    (P (2*h)).roots = upper h + (upper h).map conj := by
  let R := (P (2*h)).roots
  have inv : R.map conj = R := by
    unfold R
    rw [← (IsAlgClosed.splits _).roots_map (starRingEnd ℂ),← map_D,conj_map]
  let p := fun z : ℂ => 0 < z.im
  have low : R.filter (fun z => ¬ p z) = (upper h).map conj := by
    calc
      _ = (R.map conj).filter (fun z => ¬ p z) := by rw [inv]
      _ = (upper h).map conj := by
        rw [Multiset.filter_map]
        apply congrArg (Multiset.map conj)
        apply Multiset.filter_congr
        intro z hz
        have c := not_real hh hz
        simp only [Function.comp_apply,p,Complex.conj_im]
        rcases lt_or_gt_of_ne c with k|k <;> constructor <;> intro a <;> linarith
  exact (Multiset.filter_add_not p R).symm.trans (congrArg (R.filter p + ·) low)

theorem half_card (hh : 1 ≤ h) : (upper h).card = h := by
  have c := roots_card (2*h)
  rw [halves hh,Multiset.card_add,Multiset.card_map] at c
  omega

theorem representatives (hh : 1 ≤ h) :
    ∃ z : Fin h → ℂ, upper h = univ.val.map z := by
  have e : (upper h).toList.length = h := by rw [Multiset.length_toList,half_card hh]
  let f (i : Fin h) := (upper h).toList.get (Fin.cast e.symm i)
  refine ⟨f,?_⟩
  rw [Fin.univ_val_map]
  have t : List.ofFn f = (upper h).toList := by
    apply List.ext_get
    · rw [List.length_ofFn,e]
    intro i hi hj
    simp [f,List.get_eq_getElem]
  rw [t,Multiset.coe_toList]

theorem pair_product (hh : 1 ≤ h) {z : Fin h → ℂ} (repr : upper h = univ.val.map z)
    (F : ℤ[X]) :
    ‖((P (2*h)).roots.map (fun w => (F.map (Int.castRingHom ℂ)).eval w)).prod‖ =
      (∏ i, ‖(F.map (Int.castRingHom ℂ)).eval (z i)‖)^2 := by
  rw [halves hh,repr,Multiset.map_add,Multiset.prod_add,norm_mul,sq]
  simp only [Multiset.map_map,← prod_eq_multiset_prod,norm_prod,Function.comp_apply,
    norm_conj_eval]

end PadicSeparation.TestRoots
