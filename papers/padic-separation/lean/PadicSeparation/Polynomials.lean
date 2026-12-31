import PadicSeparation.Newton

/-! # §1. Identifying the coefficient model with integer polynomials -/

noncomputable section
open Polynomial
namespace PadicSeparation
variable {p N B : ℕ} [Fact p.Prime]

def poly (c : Coeff N) : ℤ[X] := ∑ i, C (c i) * X ^ i.val

theorem coeff_poly (c : Coeff N) (i : Fin (N+1)) : (poly c).coeff i = c i := by
  rw [poly,finsetSum_coeff]
  simp [Fin.val_inj]

theorem degree_poly (c : Coeff N) : (poly c).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.prop)

theorem poly_value (x : ℤ_[p]) (c : Coeff N) : (poly c).aeval x = value x c := by
  simp [poly,value]

def allowed (N B : ℕ) (P : ℤ[X]) :=
  P ≠ 0 ∧ P.natDegree ≤ N ∧ ∀ i, |P.coeff i| ≤ B

theorem allowed_iff (P : ℤ[X]) :
    allowed N B P ↔ ∃ c : Coeff N, c ≠ 0 ∧ bounded B c ∧ poly c = P := by
  constructor
  · rintro ⟨ne,hd,hb⟩
    let c : Coeff N := fun i => P.coeff i
    have e : poly c = P := by
      rw [poly]
      exact (Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X^i) (N+1)).trans
        (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)).symm
    refine ⟨c,?_,fun i => abs_le.mp (hb i),e⟩
    intro h
    exact ne (by rw [← e,h]; simp [poly])
  · rintro ⟨c,ne,hb,rfl⟩
    refine ⟨fun h => ne (funext fun i => by rw [← coeff_poly c i,h]; simp),degree_poly c,?_⟩
    intro i
    by_cases e : i < N+1
    · exact (coeff_poly c ⟨i,e⟩).symm ▸ abs_le.mpr (hb ⟨i,e⟩)
    · rw [coeff_eq_zero_of_natDegree_lt ((degree_poly c).trans_lt (by omega))]
      simp

/-- The supremum over the printed polynomials agrees with the maximum over the finite box. -/
theorem maxVal_eq (x : ℤ_[p]) (N B : ℕ) :
    maxVal N B x = ⨆ P : {P : ℤ[X] // allowed N B P}, ν (P.val.aeval x) := by
  apply le_antisymm
  · apply maxVal_le
    intro c hn bd
    rw [← poly_value]
    exact le_iSup_of_le ⟨poly c,allowed_iff _ |>.mpr ⟨c,hn,bd,rfl⟩⟩ le_rfl
  · apply iSup_le
    rintro ⟨P,h⟩
    obtain ⟨c,ne,bd,rfl⟩ := (allowed_iff P).mp h
    simpa only [poly_value] using le_maxVal ne bd x

end PadicSeparation
