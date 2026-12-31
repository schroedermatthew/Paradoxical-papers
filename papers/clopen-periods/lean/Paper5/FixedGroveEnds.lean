import Paper5.FixedGrove
import Paper5.BoundaryInduced
import Paper5.BoundaryCoding

/-!
# Theorem C(a), §9.2. Ends of the coset forest

Read the first arrow from each vertex. The complementary arrows on an
edge are exactly the cancellation rule for the boundary code. Reading
the ray from each successive vertex gives the coinduced function.
-/

noncomputable section
namespace Paper5.FixedGrove
open Paper4 Grove Scale Classical

variable {Γ κ X : Type} [Group Γ] [Fintype κ] [Nontrivial κ]
  [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
  {ρ : FreeGroup κ →* Γ} {hρ : Function.Injective ρ}

local notation "F" => forest ρ hρ X

theorem pointed (z : (F).Whole) (v : V Γ Unit) :
    ∃ l, z.val.val.2 v = some (step ρ v l) := by
  have ha : (F).active z.val.val.1 v := (typeK ρ hρ X _ v).1
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp (fun h => z.property v ⟨ha,h⟩)
  obtain ⟨l,rfl⟩ := (neighbors ρ v w).mp ((z.val.property v).1 w hw)
  exact ⟨l,hw⟩

def first (z : (F).Whole) : κ × Bool := (pointed z (vertex 1)).choose

theorem first_iff (z : (F).Whole) (l : κ × Bool) :
    first z = l ↔ z.val.val.2 (vertex 1) = some (step ρ (vertex 1) l) := by
  have e : z.val.val.2 (vertex 1) = some (step ρ (vertex 1) (first z)) :=
    (pointed z _).choose_spec
  rw [e,Option.some.injEq,(step_injective ρ hρ _).eq_iff]

theorem first_local : IsLocallyConstant (first (X := X) (hρ := hρ)) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro l
  rw [show first ⁻¹' {l} = {z : (F).Whole | z.val.val.2 (vertex 1) =
    some (step ρ (vertex 1) l)} from Set.ext fun z => first_iff z l]
  exact ((F).cl_label _ _).isOpen.preimage continuous_subtypeVal

theorem first_shift (z : (F).Whole) (g : Γ) (l : κ × Bool) :
    first (g⁻¹ • z) = l ↔ z.val.val.2 (vertex g) = some (step ρ (vertex g) l) := by
  rw [first_iff]
  change (z.val.val.2 (g⁻¹⁻¹ • vertex 1)).map (g⁻¹ • ·) = some _ ↔ _
  have e : g • vertex (1 : Γ) = vertex g := congrArg vertex (mul_one _)
  rw [inv_inv,e,←e,step_smul]
  cases z.val.val.2 (g • vertex 1) <;> simp [inv_smul_eq_iff]

theorem first_cancel (i : κ) (z : (F).Whole) :
    first (ρ (FreeGroup.of i) • z) = (i,true) ↔ first z ≠ (i,false) := by
  let d := ρ (FreeGroup.of i)
  have e : step ρ (vertex d⁻¹) (i,true) = vertex 1 := congrArg vertex (inv_mul_cancel _)
  have h : step ρ (vertex 1) (i,false) = vertex d⁻¹ := by
    rw [←e]
    exact back ρ _ (i,true)
  have t := first_shift z d⁻¹ (i,true)
  rw [inv_inv,e] at t
  rw [t,Ne,first_iff,h]
  exact (z.val.property _).2 _ (.inl ⟨i,e.symm⟩)

/-- The chosen end in the coordinates of every vertex of the coset. -/
theorem read_ends (ρ : FreeGroup κ →* Γ) (hρ : Function.Injective ρ)
    (X : Type) [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] :
    ∃ q : C((forest ρ hρ X).Whole, induced ρ hρ (ends κ)),
      (∀ z g, ((q z).val g).val 0 = some (first (g⁻¹ • z))) ∧
      ∀ (g : Γ) z, q (g • z) = g • q z := by
  let W := (forest ρ hρ X).Whole
  let a := (MulAction.toPermHom Γ W).comp ρ
  obtain ⟨p,hp,he⟩ := Boundary.code_first a
    (fun l => continuous_const_smul (ρ (FreeGroup.mk [l]))) first first_local first_cancel
  have eq (u : FreeGroup κ) (z : W) : p (ρ u • z) = u • p z := he u z
  let q : C(W, induced ρ hρ (ends κ)) :=
    ⟨fun z => ⟨fun g => p (g⁻¹ • z),fun g d => by
      obtain ⟨u,rfl⟩ := (MonoidHom.ofInjective hρ).surjective d
      change p ((g * ρ u)⁻¹ • z) =
        (MonoidHom.ofInjective hρ).symm ((MonoidHom.ofInjective hρ u)⁻¹) • p (g⁻¹ • z)
      rw [map_inv,MulEquiv.symm_apply_apply,mul_inv_rev,mul_smul,←map_inv,eq]⟩,
      (continuous_pi fun g : Γ => p.continuous.comp (continuous_const_smul g⁻¹)).subtype_mk _⟩
  refine ⟨q,fun z g => hp (g⁻¹ • z),fun g z => Subtype.ext (funext fun t => ?_)⟩
  change p (t⁻¹ • g • z) = p ((g⁻¹ * t)⁻¹ • z)
  rw [mul_inv_rev,inv_inv,mul_smul]

end Paper5.FixedGrove
