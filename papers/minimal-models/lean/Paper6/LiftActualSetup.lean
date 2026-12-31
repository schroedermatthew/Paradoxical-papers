import Paper6.BoardInput
import Paper6.LiftActualRules
import Paper6.LiftActualCounts
import Paper6.MarkIncidence

/-! # The numerical and marking setup for Case II (§§4–6) -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper6.Flow Paper6.Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv))

omit [ContinuousConstSMul Γ B] in
theorem fixed_sub : d.S ⊆ d.S ∪ A.T.image Inv.inv := subset_union_left

omit [ContinuousConstSMul Γ B] in
theorem arrow_sub : ∀ s ∈ A.T, s⁻¹ ∈ d.S ∪ A.T.image Inv.inv :=
  fun _ hs => mem_union_right _ (mem_image_of_mem _ hs)

/-- §4.2. Add the forest's degree and expansion to the arrow bounds.
The inequality used to pass to (14) only involves ℓ and h. -/
def setupII (big : 6 < n-ℓ) (room : (ℓ:ℝ)+2 ≤ (h:ℝ)) :
    MarkSetup D (rules A d q).readings where
  Δ := 2*(m+3) + (n+ℓ)
  η := (2*((m:ℝ)+3)-2) + ((n-ℓ:ℕ):ℝ)
  h := h
  G b := (fixedCounts d D (fixed_sub A d)).combine (A.arrowCounts b D (arrow_sub A d))
  hd b := by
    have f := fixed_bounds d D (fixed_sub A d)
    have a := A.arrow_bounds b D (arrow_sub A d)
    exact (EdgeCounts.combine_bounds f.1 a.1 f.2 a.2).1
  he b := by
    have f := fixed_bounds d D (fixed_sub A d)
    have a := A.arrow_bounds b D (arrow_sub A d)
    exact (EdgeCounts.combine_bounds f.1 a.1 f.2 a.2).2
  hη := by
    have lt : (6:ℝ) < ((n-ℓ:ℕ):ℝ) := by exact_mod_cast big
    linarith [Nat.cast_nonneg (α := ℝ) m]
  hh := by
    rw [Nat.cast_sub (by omega : ℓ ≤ n)]
    push_cast
    linarith
  C := A.incidence D
  cc b U := A.incidence_clopen D b U
  cm := A.incidence_self D
  agree b U z hz := A.incident_counts D b U (arrow_sub A d) _ hz
  target := (rules A d q).target
  lower _ _ := 0
  pat := (rules A d q).pattern
  closed := (rules A d q).pattern_closed
  rows _ _ _ _ f _ := (rules A d q).pattern_rows f

variable (big : 6 < n-ℓ) (room : (ℓ:ℝ)+2 ≤ (h:ℝ))

theorem transportII : EdgeValues.Transport (setupII A d q D big room) where
  copy := rfl
  short b k v e := by
    rcases e with ⟨a,i,j|t⟩
    · exact D.step v _ (fixed_sub A d (d.mem (j,true)))
    exact A.end_short b D v t (arrow_sub A d)
  move := endpoint_shift A d
  local_eq b U z hz x hx v near k e := by
    rcases e with ⟨a,i,j|t⟩
    · rfl
    exact A.incident_arrow D b U hz hx near t

theorem movesII : Moves (setupII A d q D big room) := by
  intro g b x y
  have e (v w : Γ) : A.multiplicity (g • b) (g*v) (g*w) = A.multiplicity b v w := by
    simp [Graph.multiplicity,A.equivariant]
  simp only [setupII,EdgeCounts.combine,fixedCounts,Graph.arrowCounts,e,mul_inv_rev,
    mul_assoc,inv_mul_cancel_left,mul_right_inj]

end Paper6.Lift
