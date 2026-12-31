import ExceptionalSets.Reverse

/-! §4.1. An affine map on each invariant residue ball is a surjective isometry. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {d : ℤ_[p]}

def Piece (s : ℕ) (f : ℤ_[p] → ℤ_[p]) (β : ℤ_[p]ˣ) :=
  Near s f ∧ ∀ x y, y ∈ ball s x → f y - f x = β.val * (y-x)

theorem Piece.metric (h : Piece s f β) : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  by_cases e : x ∈ ball s y
  · rw [dist_eq_norm_sub,h.2 y x e,norm_mul,PadicInt.norm_units,one_mul,dist_eq_norm_sub]
  have ex := h.1 x
  have ey := h.1 y
  rw [ball_closed,Metric.mem_closedBall] at ex ey e
  have u : dist (f x) y = dist x y := by
    exact IsUltrametricDist.dist_eq_max_of_dist_ne_dist (f x) x y (by
      exact ne_of_lt (lt_of_le_of_lt ex (lt_of_not_ge e))) |>.trans
      (max_eq_right (ex.trans (lt_of_not_ge e).le))
  rw [← u,dist_comm (f x) (f y)]
  have v : dist (f y) y < dist y (f x) := by
    rw [dist_comm y,u]
    exact lt_of_le_of_lt ey (lt_of_not_ge e)
  rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist (f y) y (f x) v.ne,max_eq_right v.le,dist_comm y]

theorem Piece.onto (h : Piece s f β) : Function.Surjective f := by
  intro x
  let y := x + (β⁻¹).val * (x-f x)
  have near : y ∈ ball s x := by
    unfold y
    rw [residue,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_neg.mp (by rw [neg_sub]; exact (residue _ _ _).mp (h.1 x))) _
  have e := h.2 x y near
  rw [show y-x = (β⁻¹).val * (x-f x) by simp [y],← mul_assoc,Units.mul_inv,one_mul] at e
  exact ⟨y,sub_left_inj.mp e⟩

theorem Piece.iter (h : Piece s f β) (n : ℕ) : Piece s (f^[n]) (β^n) := by
  refine ⟨h.1.iter _,fun x y hy => ?_⟩
  have it (m : ℕ) : Isometry (f^[m]) := by
    induction m with
    | zero => exact isometry_id
    | succ m hu => rw [Function.iterate_succ']; exact h.metric.comp hu
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ',Function.comp_apply,Function.comp_apply,h.2 _ _
      ((metric_ball (it n)).mpr hy),ih,pow_succ',Units.val_mul,mul_assoc]

theorem shift_near (h : (p:ℤ_[p])^s ∣ d) : Near s (fun x => x+d) := by
  intro x
  rw [residue,add_sub_cancel_left]
  exact h

theorem dvd_prec (ne : d ≠ 0) (le : s ≤ d.valuation) : (p:ℤ_[p])^s ∣ d :=
  Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation _ ne _).mpr le)

end ExceptionalSets
