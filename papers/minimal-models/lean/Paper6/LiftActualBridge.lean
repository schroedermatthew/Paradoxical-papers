import Paper6.BoardFill
import Paper6.LiftActualComplete
import Paper6.LiftActualPull
import Paper6.LiftActualSetup

/-! # Returning the completed arrays to their board (§§7.1, 10.2)

A marked input can lie over any equivariant map to the base.
At an arbitrary site use its translate to read the initial prescription. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper5.Reduction.Shapes
open Paper6.Flow Paper6.Board

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) {big : 6 < n-ℓ} {room : (ℓ:ℝ)+2 ≤ (h:ℝ)}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → (rules A d q).space}
  {t : ℕ → Test Γ B} [TopologicalSpace Z] [MulAction Γ Z]
  (u : Input (setupII A d q D big room) J E w t Z) (k : ℕ)

theorem solves_of_keeps (z : Z) (r : Row Γ m n k)
    (leg : legal (A.pullback u.base u.eqv) d q z k r)
    (keep : ∀ v (s : (format m n).slot k),
      v ∈ sitesOf (u.region k) z ∨
        endpoint (A.pullback u.base u.eqv) d z k v s ∈ sitesOf (u.region k) z →
      (r v s).val = (u.pre k (v⁻¹ • z) 1 s).val) :
    u.Solves k z r := by
  refine ⟨(legal_pull A d q u.base u.eqv k z r).mp leg,fun v s hv => ?_⟩
  apply Subtype.ext
  rw [← u.at_root]
  apply keep
  rw [endpoint_pull]
  exact hv.imp ((u.sites k z _).mpr) ((u.sites k z _).mpr)

variable [ContinuousConstSMul Γ Z] [MeasurableSpace Z] [BorelSpace Z]

theorem solutions_of_copies
    (large : q+1+h+ℓ+2 ≤ n-ℓ-h)
    (v : Bool → PreRow (A.pullback u.base u.eqv) d (k+1) q)
    (count : ∀ b, (v b).Counts D (fixed_sub A d) (arrow_sub A d) h)
    (p : ∀ b, (v b).p = target q b) (reg : ∀ b, (v b).P = u.region k)
    (data : ∀ s z, Copies.old v s z = (u.pre k z 1 s).val)
    (mb : ∀ b, (v b).BorelInput) : u.Solutions k := by
  have out (z : Z) (r : Row Γ m n k)
      (hr : legal (A.pullback u.base u.eqv) d q z k r ∧ Copies.Keeps v z r) :
      u.Solves k z r := by
    refine solves_of_keeps A d q D u k z r hr.1 fun x s e => ?_
    rw [← data]
    exact hr.2 x s (by rwa [reg])
  obtain ⟨r,hr,mr,er⟩ := Copies.equation18 v count large p mb
  refine ⟨⟨r,fun z => out z _ (hr z),mr,er⟩,fun z hz => ?_⟩
  have ok (b) := out z _ (Copies.solves v count large p b z)
  exact ⟨_,_,ok false,ok true,Copies.two v count large z (by rwa [reg])⟩

end Paper6.Lift
