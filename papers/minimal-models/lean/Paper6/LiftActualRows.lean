import Paper6.LiftActualFill
import Paper6.LiftActualRead

/-! # The lifted assignments in their board slots (§10.2)

The finite row set I determines the forest's copies. The map reads
coordinates at all sites by translating the end assignment to the identity. -/

noncomputable section
namespace Paper6.Lift
open scoped Paper5.Grove
open Classical Finset Paper5 Paper5.Exterior Paper5.Reduction Paper6.Flow Paper6.Board

abbrev height (I : Rows) (c : I × Bool) : ℕ := ix c.1.val + 1

theorem height_eq (I : Rows) (c : I × Bool) : height I c = c.1.val.val :=
  Nat.sub_add_cancel c.1.val.property

namespace Partial
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {I : Rows} [Fintype I]
  {m n ℓ h q : ℕ} {d : Basis Γ m} {A : Graph Γ X n ℓ}
  {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}
  (u : Partial A d (height I) q) (count : u.Counts D hs ha h)
  (size : q = 2*h+4) (room : q+2*h+4 ≤ m+3)

local notation "R" => u.residual count size room

def field (w : I) (e : (format m n).slot (ix w.val)) : C((R).Omega,ℤ) :=
  Sum.elim (u.filledF count size room (w,e.1) e.2.1)
    (u.filledA count size room (w,e.1) e.2.1) e.2.2

theorem in_range (w : I) (e : (format m n).slot (ix w.val)) (z : (R).Omega) :
    u.field count size room w e z ∈ Set.Icc (-((format m n).C (ix w.val) : ℤ))
      ((format m n).C (ix w.val) : ℤ) := by
  change u.field count size room w e z ∈ Set.Icc (-(↑(1:ℕ) : ℤ)) (↑(1:ℕ) : ℤ)
  rw [Nat.cast_one,Set.mem_Icc,← abs_le]
  rcases e with ⟨b,i,j|t⟩
  · exact u.boundedF count size room (w,b) i j z
  exact u.boundedA count size room (w,b) i t z

def row (w : I) : C((R).Omega,Row Γ m n (ix w.val)) where
  toFun z v e := ⟨u.field count size room w e (v⁻¹ • z),u.in_range count size room w e _⟩
  continuous_toFun := continuous_pi fun v => continuous_pi fun e =>
    ((u.field count size room w e).continuous.comp (continuous_const_smul v⁻¹)).subtype_mk _

theorem row_shift (w : I) (g : Γ) (z : (R).Omega) :
    u.row count size room w (g • z) = g • u.row count size room w z := by
  funext v e
  apply Subtype.ext
  change u.field count size room w e (v⁻¹ • g • z) =
    u.field count size room w e ((g⁻¹*v)⁻¹ • z)
  rw [mul_inv_rev,inv_inv,mul_smul]

theorem row_root (w : I) (e : (format m n).slot (ix w.val)) (z : (R).Omega) :
    (u.row count size room w z 1 e).val = u.field count size room w e z := by
  change u.field count size room w e ((1:Γ)⁻¹ • z) = _
  rw [inv_one,one_smul]

/-- Each row is legal at the projected base point, with both copies
and all layers satisfying their own prescribed divergence. -/
theorem row_legal (p : ∀ c, u.p c = target q c.2) (w : I) (z : (R).Omega) :
    (rules A d q).legal ((R).proj z) (ix w.val) (u.row count size room w z) := by
  intro g b i
  have eq : g • ((R).proj z,u.row count size room w z) =
      ((R).proj (g • z),u.row count size room w (g • z)) :=
    Prod.ext rfl (u.row_shift count size room w g z).symm
  rw [eq]
  constructor
  · rw [read_div A d (R).proj (R).proj_smul (u.row count size room w)
      (u.row_shift count size room w) b (u.filledF count size room (w,b))
      (u.filledA count size room (w,b))
      (fun i j y => u.row_root count size room w (b,i,.inl j) y)
      (fun i t y => u.row_root count size room w (b,i,.inr t) y)]
    exact (u.filled_div count size room (w,b) i (g • z)).trans (p _)
  intro t ht
  exact (u.row_root count size room w (b,i,.inr t) (g • z)).trans
    (u.loops (w,b) i t ((R).proj (g • z)) ht)

/-- The original prescribed value, with zero used away from protection. -/
def old (w : I) (e : (format m n).slot (ix w.val)) : C(X,ℤ) :=
  Sum.elim (u.f (w,e.1) e.2.1) (u.a (w,e.1) e.2.1) e.2.2

theorem row_keeps (w : I) (z : (R).Omega) (v : Γ) (e : (format m n).slot (ix w.val))
    (hit : v ∈ sitesOf (u.P (w,e.1)) ((R).proj z) ∨
      endpoint A d ((R).proj z) (ix w.val) v e ∈ sitesOf (u.P (w,e.1)) ((R).proj z)) :
    (u.row count size room w z v e).val = u.old w e (v⁻¹ • (R).proj z) := by
  rcases e with ⟨b,i,j|t⟩
  · apply u.kept count size room (w,b) i j (v⁻¹ • z)
    change v⁻¹ • (R).proj z ∈ u.P (w,b) ∨ (v*d.pos j)⁻¹ • (R).proj z ∈ u.P (w,b) at hit
    rw [mul_inv_rev,mul_smul] at hit
    exact hit
  rfl

end Partial
end Paper6.Lift
