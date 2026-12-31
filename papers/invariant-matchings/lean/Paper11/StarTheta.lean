import Paper11.StarCharges

/-!
# Paper 11: the second charge on sets of slices (Section 10.3)

On the ends of the arm `j` over a clopen set `C` of the new coordinate the second charge is `a θ(C) + c_j ∫_C t dθ` for the arms at side `0` and `a θ(C)` for the arms at side `1`.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-- The mass of a rectangle. -/
theorem cellVal_fst (r : X.K) {A : Set (Fin (X.S.L + 1) × X.S.B.P)} (hA : IsClopen A) (C : Set Cube) : (X.cellVal r (A ×ˢ C)).1 = (X.S.kkPair A).1 * X.N.ρ C := by
  classical
  rw [cellVal, X.withCube_rect _ _ hA]

/-- The second charge of a rectangle. -/
theorem cellVal_theta {A : Set (Fin (X.S.L + 1) × X.S.B.P)} (hA : IsClopen A) (C : Set Cube) : (X.cellVal 0 (A ×ˢ C)).2.2 = (X.S.kkPair A).1 • X.N.θ C := by
  classical
  rw [cellVal, X.withCube_rect _ _ hA, markr_apply, zero_smul, add_zero]
  change (if X.ω₀ ∈ C then X.widen (X.S.kkPair A).2 else 0).2 + (X.S.kkPair A).1 • (X.N.κ C).2.2 = _
  have h1 : (if X.ω₀ ∈ C then X.widen (X.S.kkPair A).2 else 0).2 = 0 := by split_ifs <;> rfl
  rw [h1, zero_add]; rfl

theorem theta_halves {C : Set Cube} (hC : IsClopen C) : X.N.θ C = X.N.θ (C ∩ half true) + X.N.θ (C ∩ half false) := by
  have h1 : C = (C ∩ half true) ∪ (C ∩ half false) := by rw [← inter_union_distrib_left, half_union, inter_univ]
  have h2 := X.N.κ.union (hC.inter (isClopen_half true)) (hC.inter (isClopen_half false)) (half_disjoint.mono inter_subset_right inter_subset_right)
  rw [← h1] at h2
  exact congrArg (fun v => v.2.2) h2

/-- **The second charge on the ends of an arm over a set of slices.** -/
theorem theta_arm (e : Bool) (j : Fin p.d) {C : Set Cube} (hC : IsClopen C) : (X.cellVal 0 (X.arm e j ∩ univ ×ˢ C)).2.2 =
    (bracket p.d : X.K) • X.N.θ C + (if e then 0 else (coef n j : X.K)) • X.N.tInt C := by
  have hc : ∀ b, IsClopen (X.armSec e j b ×ˢ (C ∩ half b)) := fun b => (X.isClopen_armSec e j b).prod (hC.inter (isClopen_half b))
  have hd : Disjoint (X.armSec e j true ×ˢ (C ∩ half true)) (X.armSec e j false ×ˢ (C ∩ half false)) :=
    disjoint_left.2 fun v h h' => disjoint_left.1 half_disjoint h.2.2 h'.2.2
  rw [X.arm_eq, (X.cellVal 0).union (hc true) (hc false) hd]
  change (X.cellVal 0 _).2.2 + (X.cellVal 0 _).2.2 = _
  rw [X.cellVal_theta (X.isClopen_armSec e j true), X.cellVal_theta (X.isClopen_armSec e j false), X.kkPair_armSec, X.kkPair_armSec, X.theta_halves hC, NewCoord.tInt]
  refine LocallyConstant.ext fun v => ?_
  change ((bracket p.d : X.K) + (if e then 0 else (coef n j : X.K) * (sgn X.K true * X.ε))) * (X.N.θ (C ∩ half true)) v +
      ((bracket p.d : X.K) + (if e then 0 else (coef n j : X.K) * (sgn X.K false * X.ε))) * (X.N.θ (C ∩ half false)) v =
    (bracket p.d : X.K) * ((X.N.θ (C ∩ half true)) v + (X.N.θ (C ∩ half false)) v) +
      (if e then 0 else (coef n j : X.K)) * (X.ε * (X.N.θ (C ∩ half true)) v - X.ε * (X.N.θ (C ∩ half false)) v)
  cases e
  · simp only [Bool.false_eq_true, ite_false, sgn, ite_true]; ring
  · simp only [ite_true]; ring

end Star

end Paper11
