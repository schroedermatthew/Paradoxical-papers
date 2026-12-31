import Paper8.ExampleActions

/-! §11. Explicit inclusion of the small action as the zero-translation
subgroup of the full affine action. Both use the very same label. -/

namespace Paper8.Plane
open SemidirectProduct
noncomputable section

def inclusion : H →* Γ₀ where
  toFun g := ⟨g.left,inr g.right⟩
  map_one' := by change (⟨1,inr 1⟩ : Γ₀) = 1; rw [map_one]; rfl
  map_mul' g h := by
    refine SemidirectProduct.ext (Subtype.ext (funext fun i => ?_)) (map_mul inr _ _)
    change g.left.val i * h.left.val (g.right⁻¹ • i) =
      g.left.val i * h.left.val ((inr g.right : Aff)⁻¹ • i)
    rw [← map_inv]
    change _ = g.left.val i * h.left.val (0 + (g.right⁻¹).val.toAdd i)
    rw [zero_add]
    rfl

theorem inclusion_injective : Function.Injective inclusion := by
  intro g h eq
  exact SemidirectProduct.ext (congrArg (fun a : Γ₀ => a.left) eq) (congrArg π₀ eq)

theorem range_inclusion (g : Γ₀) : g ∈ inclusion.range ↔ g.right.left = 1 := by
  constructor
  · rintro ⟨a,rfl⟩
    rfl
  · intro h
    exact ⟨⟨g.left,g.right.right⟩,SemidirectProduct.ext rfl
      (SemidirectProduct.ext h.symm rfl)⟩

theorem restricted_label : π₀.comp inclusion = πH := rfl

theorem restricted_action (θ : Rotate.Circle) (g : H) (y : K V) :
    let _ := smallAction Ends.Space θ
    let _ := fullAction Ends.Space θ
    inclusion g • y = g • y := by
  intro _ _
  refine Prod.ext rfl (funext fun i => ?_)
  change y.2 ((inr g.right : Aff)⁻¹ • i) + (g.left.val i).toAdd • θ =
    y.2 (g.right⁻¹ • i) + (g.left.val i).toAdd • θ
  rw [← map_inv]
  change y.2 (0 + (g.right⁻¹).val.toAdd i) + (g.left.val i).toAdd • θ = _
  rw [zero_add]
  rfl

end
end Paper8.Plane
