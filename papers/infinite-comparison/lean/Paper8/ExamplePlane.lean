import Paper8.ExampleMatrices
import Paper8.ExampleTranslated
import Paper8.ExampleLamps

/-! §11.2. The affine action of lattice translations and the two shears.
Regroup the semidirect product by making the full affine group act on
the lamps. The quotient label retains only the linear component. -/

noncomputable section
namespace Paper8.Plane
open SemidirectProduct Rotate

def linear : Q →* MulAut (Multiplicative V) :=
  (MulAutMultiplicative V).symm.toMonoidHom.comp matrices.subtype

abbrev Aff := SemidirectProduct (Multiplicative V) Q linear

instance : MulAction Q V where
  smul q v := q.val.toAdd v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : MulAction Aff V where
  smul g v := g.left.toAdd + g.right.val.toAdd v
  one_smul x := show (0 : V) + x = x from zero_add _
  mul_smul g h v := by
    change g.left.toAdd + g.right.val.toAdd h.left.toAdd +
      g.right.val.toAdd (h.right.val.toAdd v) =
      g.left.toAdd + g.right.val.toAdd (h.left.toAdd + h.right.val.toAdd v)
    rw [map_add,add_assoc]

abbrev H := Wreath Z Q V
abbrev Γ₀ := Wreath Z Aff V

abbrev π₀ := label (rightHom : Aff →* Q) V
abbrev πH := label (MonoidHom.id Q) V

theorem undo (a : Q) (w v : V) :
    (⟨Multiplicative.ofAdd (a.val.toAdd w),a⟩ : Aff)⁻¹ • v = site a v - w := by
  change a.val.toAdd.symm (-(a.val.toAdd w)) + a.val.toAdd.symm v =
    a.val.toAdd.symm v - w
  rw [map_neg,AddEquiv.symm_apply_apply,sub_eq_add_neg,add_comm]

variable {X C : Type} [MulAction Q X] [AddCommGroup C]

abbrev fullAction (X : Type) [MulAction Q X] (θ : C) :=
  action X V θ (rightHom : Aff →* Q)

abbrev smallAction (X : Type) [MulAction Q X] (θ : C) :=
  action X V θ (MonoidHom.id Q)

theorem lifts (θ : C) (a : Q) (w : V) {d : ℕ} (v : Fin d → V)
    (hv : Function.Injective v) (f : Fin d → ℤ) :
    let _ := fullAction X θ
    ∃ g : Γ₀, π₀ g = a ∧ ∀ y : X × (V → C),
      (g • y).1 = a • y.1 ∧ ∀ j, (g • y).2 (v j) = y.2 (site a (v j) - w) + f j • θ := by
  let _ := fullAction X θ
  obtain ⟨l,hl⟩ := finite_lamps v hv f
  let r : Aff := ⟨Multiplicative.ofAdd (a.val.toAdd w),a⟩
  refine ⟨⟨l,r⟩,rfl,fun y => ⟨rfl,fun j => ?_⟩⟩
  change y.2 (r⁻¹ • v j) + (l.val (v j)).toAdd • θ = _
  rw [hl,undo]

variable [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Q X]
    [TopologicalSpace C] [CompactSpace C] [IsTopologicalAddGroup C]

/-- Proposition 10, the conclusion for the action with translations.
This holds for every compact minimal first factor. -/
theorem multiplicity_one (θ : C) (ht : DenseRange fun n : ℤ => n • θ)
    (hm : MulAction.IsMinimal Q X) {O : Set (X × (V → C))}
    (ho : IsOpen O) (hne : O.Nonempty) :
    let _ := fullAction X θ
    mπ π₀ O = 1 := by
  let _ := fullAction X θ
  refine Digits.one_of_cover π₀ hne (Digits.translated_cover π₀ θ ht hm
    (shear⁻¹) ?_ site affine (lifts θ) ho hne)
  intro i j h
  simp only [inv_pow,inv_inj] at h
  exact shear_injective h

end Paper8.Plane
