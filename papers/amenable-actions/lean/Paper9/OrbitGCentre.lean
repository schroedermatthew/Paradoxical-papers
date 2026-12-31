import Paper9.OrbitGPiece

/-! A commuting element with a fixed point is the identity on the
entire component. Thus the central image acts freely. -/

open Set
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (W : Subgroup G) [W.Normal] [W.FiniteIndex]

def returns (x : X) : Subgroup G where
  carrier := {g | g • x ∈ piece W x}
  one_mem' := by
    change (1 : G) • x ∈ piece W x
    rw [one_smul]
    exact piece_self _ _
  mul_mem' := by
    intro g h a b
    change (g*h) • x ∈ piece W x
    rw [mul_smul]
    exact piece_sub (show g • x ∈ piece W x from a) (piece_move g (show h • x ∈ piece W x from b))
  inv_mem' := by
    intro g a
    exact piece_inv (g := g) a

theorem piece_component (hm : MulAction.IsMinimal G X) (x : X) :
    Component (returns W x) (piece W x) := by
  refine ⟨piece_clopen hm x,⟨x,piece_self _ _⟩,?_⟩
  intro g y hy
  constructor
  · intro h
    have : x ∈ piece W y := by rw [piece_eq hm hy]; exact piece_self _ _
    exact piece_sub h (piece_move g this)
  intro h
  exact piece_sub (show g • x ∈ piece W x from h) (piece_move g hy)

theorem component_kernel (hm : MulAction.IsMinimal G X) (x : X)
    (g : G) (com : ∀ w ∈ W, w*g = g*w) (y : X) (hy : y ∈ piece W x) (h : g • y = y) :
    ∀ z ∈ piece W x, g • z = z := by
  rw [← piece_eq hm hy]
  apply show (piece W y ⊆ {z : X | g • z = z}) → _ from fun a z hz => a hz
  apply closure_minimal _ (isClosed_eq (continuous_const_smul g) continuous_id)
  rintro _ ⟨w,rfl⟩
  change g • w.val • y = w.val • y
  rw [← mul_smul,← com _ w.property,mul_smul,h]

end Paper9.OrbitG
