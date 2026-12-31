import Paper9.LampStrips

/-! §11, Question 2. Free minimal Cantor actions of the binary
lamplighter group have the orbits of one homeomorphism. -/
open Set Paper8 TopologicalSpace
open scoped Pointwise Classical
noncomputable section
namespace Paper9.LampInterval
open Bits Dim Embed

instance : Countable L := by
  have : Countable Z := Countable.of_equiv _ Multiplicative.ofAdd
  exact inferInstanceAs (Countable (Wreath K Z Z))

lemma finitely_generated : IsMulFG L := by
  let U : Z → Set Z := fun _ => univ
  have hU : ∀ (g i y : Z), g • y ∈ U (g • i) ↔ y ∈ U i := fun _ _ _ => Iff.rfl
  obtain ⟨e⟩ := Bits.wreath hU (fun x _ _ h => mul_right_cancel h)
    (fun _ => univ_nonempty)
  have := Bits.gamma_fg hU
  exact IsMulFG.of_surjective e.symm.toMonoidHom e.symm.surjective

def quotient : (L ⧸ N) ≃* Z :=
  QuotientGroup.quotientKerEquivOfSurjective pr SemidirectProduct.rightHom_surjective

lemma amenable : Amenable L := by
  have comm (a b : N) : a*b = b*a := by
    have x : a.val.right = 1 := a.property
    have y : b.val.right = 1 := b.property
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ (mul_comm a.val.right b.val.right)
    change a.val.left * lampShift K Z Z a.val.right b.val.left =
      b.val.left * lampShift K Z Z b.val.right a.val.left
    rw [x,y,map_one]
    exact mul_comm _ _
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := comm }
  exact Amenable.extension N (Amenable.comm _) (Amenable.transport quotient.symm Amenable.cyclic)

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ZeroDimensionalSpace X] [MulAction L X] [ContinuousConstSMul L X]

theorem free_dimension (free : Free L X) : ∃ b, Dimension L X b := by
  have h : Good N X := rise bot_le (good_bot free) lamp_boxes
  have := finitely_generated
  have fg : IsMulFG (⊤ : Subgroup L) :=
    IsMulFG.of_surjective Subgroup.topEquiv.symm.toMonoidHom Subgroup.topEquiv.symm.surjective
  apply dimension
  apply rise le_top h
  apply boxes le_top fg
  intro g _ k _
  apply quotient.injective
  change pr (g*k) = pr (k*g)
  rw [map_mul,map_mul,mul_comm]

theorem property_q (free : Free L X) : PropertyQ L X := by
  obtain ⟨b,p⟩ := free_dimension free
  exact proposition23_rows (fun _ => ⊤) monotone_const (fun _ => ⟨0,trivial⟩)
    (fun _ => ⟨b,p.rows free⟩)

end Paper9.LampInterval

namespace Paper9
open LampInterval TopologicalSpace Embed
variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X]
    [BorelSpace X] [MulAction L X] [ContinuousConstSMul L X]

/-- §11, Question 2, the free binary lamplighter case. -/
theorem free_lamplighter (hm : MulAction.IsMinimal L X) (free : Free L X) :
    SingleHomeomorphism (Orbit L (X := X)) := by
  have bd : Tower.Boundary L X := by
    intro μ _ _ g
    by_cases h : g = 1
    · simp [h]
    have e : {x : X | g • x = x} = ∅ :=
      eq_empty_of_forall_notMem fun x he => h (free x (he.trans (one_smul L x).symm))
    rw [e,frontier_empty,MeasureTheory.measure_empty]
  exact (theoremE' hm bd LampInterval.amenable).mpr (corollary24 (property_q free))

end Paper9
