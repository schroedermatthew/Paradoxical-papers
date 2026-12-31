import PadicSeparation.Exceptional

/-! # §5. Inversion and the exceptional multipliers in the full p-adic field -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

/-- The original multiplier when it is integral, otherwise its reciprocal. -/
def integralPart (x : ℚ_[p]) : ℤ_[p] :=
  ⟨if 0 ≤ x.valuation then x else x⁻¹,by
    apply (Padic.norm_le_one_iff_val_nonneg _).mpr
    split
    · assumption
    rw [Padic.valuation_inv]
    omega⟩

theorem integralPart_coe (x : ℚ_[p]) : (integralPart x : ℚ_[p]) =
    if 0 ≤ x.valuation then x else x⁻¹ := rfl

namespace Annuli

/-- The annulus of fixed valuation d, excluding the origin. -/
def shell (p : ℕ) [Fact p.Prime] (d : ℤ) : Set ℚ_[p] :=
  {x | x ≠ 0 ∧ x.valuation = d}

variable {d : ℤ} {x y : ℚ_[p]} {A : Set ℚ_[p]}

theorem inverse (h : x ∈ shell p d) : x⁻¹ ∈ shell p (-d) :=
  ⟨inv_ne_zero h.1,by rw [Padic.valuation_inv,h.2]⟩

/-- At valuation -d this is p^(-2d). At valuation d the reciprocal
map rescales distances by the inverse factor p^(2d). -/
theorem distance (a : x ∈ shell p d) (b : y ∈ shell p d) :
    dist x⁻¹ y⁻¹ = (p:ℝ)^(2*d) * dist x y := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [dist_inv_inv₀ a.1 b.1,Padic.norm_eq_zpow_neg_valuation a.1,
    Padic.norm_eq_zpow_neg_valuation b.1,a.2,b.2,← zpow_add₀ pos.ne',
    ← neg_add,← two_mul,zpow_neg,div_inv_eq_mul,mul_comm]

theorem dim_le (h : A ⊆ shell p d) :
    dimH ((fun x => x⁻¹) '' A) ≤ dimH A := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  let c : ℝ≥0 := ⟨(p:ℝ)^(2*d),by positivity⟩
  have lip : LipschitzOnWith c (fun x => x⁻¹) A :=
    LipschitzOnWith.of_dist_le_mul (fun _ a _ b => (distance (h a) (h b)).le)
  exact lip.dimH_image_le

theorem dim_eq (h : A ⊆ shell p d) :
    dimH ((fun x => x⁻¹) '' A) = dimH A := by
  have sub : (fun x => x⁻¹) '' A ⊆ shell p (-d) := by
    rintro _ ⟨x,hx,rfl⟩
    exact inverse (h hx)
  refine le_antisymm (dim_le h) ?_
  have eq : (fun x => x⁻¹) '' ((fun x => x⁻¹) '' A) = A := by
    rw [Set.image_image,show (fun x : ℚ_[p] => x⁻¹⁻¹) = id from funext inv_inv,Set.image_id]
  have l := dim_le sub
  rw [eq] at l
  exact l

theorem embedding : Isometry (fun x : ℤ_[p] => (x : ℚ_[p])) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm_sub,dist_eq_norm_sub,← PadicInt.coe_sub,PadicInt.norm_coe]

/-- A dimension-zero set of integral parameters pulls back to a
dimension-zero set of multipliers in the whole field. -/
theorem transfer {E : Set ℤ_[p]} (h : dimH E = 0) :
    dimH (integralPart ⁻¹' E) = 0 := by
  let T := (fun x : ℤ_[p] => (x : ℚ_[p])) '' E
  let U := fun d : ℤ => (fun x => x⁻¹) '' (T ∩ shell p d)
  have t : dimH T = 0 := (embedding.dimH_image E).trans h
  have u (d : ℤ) : dimH (U d) = 0 := by
    rw [show dimH (U d) = dimH (T ∩ shell p d) from dim_eq Set.inter_subset_right]
    exact bot_unique ((dimH_mono Set.inter_subset_left).trans_eq t)
  have sub : integralPart ⁻¹' E ⊆ T ∪ ⋃ d, U d := by
    intro x hx
    have mem : (integralPart x : ℚ_[p]) ∈ T := ⟨_,hx,rfl⟩
    rw [integralPart_coe] at mem
    split at mem
    · exact Or.inl mem
    next neg =>
      have ne : x ≠ 0 := by rintro rfl; simp at neg
      exact Or.inr (Set.mem_iUnion.mpr ⟨-x.valuation,x⁻¹,
        ⟨mem,inv_ne_zero ne,Padic.valuation_inv x⟩,inv_inv x⟩)
  exact bot_unique ((dimH_mono sub).trans_eq (by simp [dimH_union,dimH_iUnion,t,u]))

end Annuli
end PadicSeparation
