import Mathlib.MeasureTheory.SetAlgebra
import Paper5.Charges
import Paper5.Threshold

/-! # The compact model for an invariant algebra (§2.1)

Evaluate all membership tests at once and close the image. The clopens
of the resulting compact space pull back to exactly the original sets.
No countability assumption on the algebra or group is needed.
-/

noncomputable section
open Classical Set TopologicalSpace MeasureTheory
namespace Paper5

structure SetSystem (Γ X : Type*) [Group Γ] [MulAction Γ X] where
  sets : Set (Set X)
  algebra : IsSetAlgebra sets
  stable : ∀ g : Γ, ∀ U ∈ sets, (g • ·) ⁻¹' U ∈ sets

namespace SetSystem
variable {Γ X : Type*} [Group Γ] [MulAction Γ X] (A : SetSystem Γ X)

def test (x : X) (i : A.sets) : Bool := decide (x ∈ i.val)

abbrev Space := ↥(closure (range A.test))

def point (x : X) : A.Space := ⟨A.test x,subset_closure (mem_range_self x)⟩

instance stoneCompact : CompactSpace A.Space := isCompact_iff_compactSpace.mp
  isClosed_closure.isCompact

theorem dense : DenseRange A.point := by
  intro z
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  exact z.property

def move (g : Γ) (i : A.sets) : A.sets :=
  ⟨(g • ·) ⁻¹' i.val,A.stable _ _ i.property⟩

def act (g : Γ) (z : A.Space) : A.Space := by
  let f := fun u : A.sets → Bool => fun i => u (A.move g i)
  have c : Continuous f := continuous_pi fun i => continuous_apply _
  refine ⟨f z.val,?_⟩
  have h : MapsTo f (range A.test) (range A.test) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨g • x,by ext i; simp [f,test,move]⟩
  exact h.closure c z.property

instance stoneAction : MulAction Γ A.Space where
  smul := A.act
  one_smul z := by
    refine Subtype.ext (funext fun i => congrArg z.val ?_)
    exact show A.move 1 i = i by ext; simp [move]
  mul_smul g h z := by
    apply Subtype.ext
    funext i
    exact congrArg z.val (show A.move (g*h) i = A.move h (A.move g i) by ext; simp [move,mul_smul])

instance stoneContinuous : ContinuousConstSMul Γ A.Space where
  continuous_const_smul g :=
    (continuous_pi (fun i => (continuous_apply (A.move g i)).comp
      (continuous_subtypeVal (p := fun u => u ∈ closure (range A.test))))).subtype_mk _

theorem point_smul (g : Γ) (x : X) : A.point (g • x) = g • A.point x := by
  refine Subtype.ext (funext fun i => ?_)
  change A.test (g • x) i = A.test x (A.move g i)
  simp [test,move]

def cell (i : A.sets) : Clopens A.Space :=
  ⟨{z | z.val i = true},(isClopen_discrete {true}).preimage
    ((continuous_apply i).comp continuous_subtypeVal)⟩

theorem point_cell (i : A.sets) (x : X) : A.point x ∈ A.cell i ↔ x ∈ i.val := by
  change decide (x ∈ i.val) = true ↔ _
  simp

theorem trace_mem (U : Clopens A.Space) : A.point ⁻¹' (U : Set A.Space) ∈ A.sets := by
  obtain ⟨D,h⟩ := (isOpen_induced_iff.mp U.isClopen.isOpen)
  have cover (z : U) : ∃ s : Finset A.sets, ∀ y : A.Space,
      (∀ i ∈ s, y.val i = z.val.val i) → y ∈ U := by
    obtain ⟨s,V,hV,hsub⟩ := isOpen_pi_iff.mp h.1 z.val.val
      (show z.val ∈ Subtype.val ⁻¹' D by rw [h.2]; exact z.property)
    refine ⟨s,fun y hy => ?_⟩
    change y ∈ (U : Set A.Space)
    rw [←show Subtype.val ⁻¹' D = (U : Set A.Space) from h.2]
    exact hsub (fun i hi => by rw [hy i hi]; exact (hV i hi).2)
  choose s hs using cover
  let B (z : U) := ⋂ i ∈ s z, {y : A.Space | y.val i = z.val.val i}
  have op (z : U) : IsOpen (B z) := isOpen_biInter_finset fun i _ =>
    (isOpen_discrete ({z.val.val i} : Set Bool)).preimage
      (show Continuous (fun y : A.Space => y.val i) from (continuous_apply i).comp continuous_subtypeVal)
  obtain ⟨t,ht⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover B op
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_iInter₂.mpr (fun _ _ => rfl)⟩)
  have eq : (U : Set A.Space) = ⋃ z ∈ t, B z := by
    refine Subset.antisymm ht ?_
    intro y hy
    obtain ⟨z,_,hz⟩ := mem_iUnion₂.mp hy
    exact hs z y (fun i hi => mem_iInter₂.mp hz i hi)
  rw [eq]
  simp only [B,preimage_iUnion,preimage_iInter]
  refine A.algebra.biUnion_mem _ fun z _ => A.algebra.biInter_mem _ fun i _ => ?_
  change {x | A.test x i = z.val.val i} ∈ A.sets
  cases z.val.val i
  · simp only [test,decide_eq_false_iff_not]
    exact A.algebra.compl_mem i.property
  simp [test]

def trace (U : Clopens A.Space) : A.sets :=
  ⟨A.point ⁻¹' (U : Set A.Space),A.trace_mem U⟩

theorem trace_cell (i : A.sets) : A.trace (A.cell i) = i :=
  Subtype.ext (Set.ext fun x => A.point_cell i x)

theorem ext {U V : Clopens A.Space} (h : ∀ x, A.point x ∈ U ↔ A.point x ∈ V) :
    U = V := by
  have e := A.dense.equalizer (charFn U).continuous (charFn V).continuous
    (funext fun x => by simp only [Function.comp_apply,charFn_apply,h x])
  apply SetLike.ext
  intro z
  have he := congrFun e z
  clear e
  by_cases t : z ∈ U <;> by_cases r : z ∈ V <;> simp_all [charFn_apply]

theorem cell_trace (U : Clopens A.Space) : A.cell (A.trace U) = U :=
  A.ext (fun x => A.point_cell _ x)

end SetSystem
end Paper5
