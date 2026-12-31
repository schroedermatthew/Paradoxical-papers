import Paper6.MarkActualPartialII
import Paper6.LiftActualRows

/-! # The continuous partial assignment at finite stages (§10.2) -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5 Paper5.Exterior Paper5.Reduction Paper5.Reduction.Shapes
open Paper6.Flow Paper6.Board

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) {big : 6 < n-ℓ} {room : (ℓ:ℝ)+2 ≤ (h:ℝ)}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → (rules A d q).space}
  {t : ℕ → Test Γ B} [TopologicalSpace Z] [MulAction Γ Z]
  (u : Input (setupII A d q D big room) J E w t Z)
variable {N : ℕ} (geo : Geometry D J N) (empty : ∀ z i, N ≤ i → u.mark z i = ∅)

include geo empty in
theorem preII_continuous (k : ℕ) (e : (format m n).slot k) :
    Continuous (fun z => (u.pre k z 1 e).val) := by
  have ct := EdgeValues.continuous (transportII A d q D big room) geo u.cl empty w k
  exact continuous_subtypeVal.comp ((continuous_apply e).comp ((Track.read 1).comp ct))

/-- A single choice on the base supplies both copies of every requested row. -/
def finiteII (I : Rows) : Partial (A.pullback u.base u.eqv) d (height I) q where
  P c := u.region (ix c.1.val)
  cl _c := EdgeValues.protected_clopen u.cl empty J _
  p c := target q c.2
  copy c := (preII A d q D u (ix c.1.val) c.2).copy
  f c i a := ⟨(preII A d q D u (ix c.1.val) c.2).f i a,
    preII_continuous A d q D u geo empty _ _⟩
  a c i r := ⟨(preII A d q D u (ix c.1.val) c.2).a i r,
    preII_continuous A d q D u geo empty _ _⟩
  boundF c := (preII A d q D u (ix c.1.val) c.2).boundF
  boundA c := (preII A d q D u (ix c.1.val) c.2).boundA
  loops c := (preII A d q D u (ix c.1.val) c.2).loops
  zeroF c := (preII A d q D u (ix c.1.val) c.2).zeroF
  zeroA c := (preII A d q D u (ix c.1.val) c.2).zeroA
  inside c := (preII A d q D u (ix c.1.val) c.2).inside

theorem finiteII_count (I : Rows) :
    (finiteII A d q D u geo empty I).Counts D (fixed_sub A d) (arrow_sub A d) h :=
  fun c => preII_count A d q D u (ix c.1.val) c.2

end Paper6.Lift
