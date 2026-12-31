import Paper9.CutAlgebra
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Compactness.Compact
import Paper9.CutProposition

/-! §§3.1–3.2. A compact symbolic model of finite chart data. Each clopen
set of the model pulls back to a finite Boolean combination of translates. -/
open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X D : Type} [Group G] [MulAction G X] {C : Set X → Prop}

lemma cylinders {L : Type} [TopologicalSpace L] [DiscreteTopology L]
    {S : Set (G → L)} [CompactSpace S] (e : X → S)
    (h : Law G C) (t : ∀ g l, C {x | (e x).val g = l})
    (U : Set S) (hu : IsClopen U) : C (e ⁻¹' U) := by
  have aux (z : U) : ∃ W : Set S, IsOpen W ∧ z.val ∈ W ∧ W ⊆ U ∧ C (e ⁻¹' W) := by
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu.2
    obtain ⟨F,u,mem,sub⟩ := isOpen_pi_iff.mp hv z.val.val z.property
    refine ⟨{w | ∀ g ∈ F, w.val g = z.val.val g},?_,fun _ _ => rfl,
      fun w hw => sub (fun g hg => ?_),h.each F _ (fun g => t g _)⟩
    · have eq : {w : S | ∀ g ∈ F, w.val g = z.val.val g} =
          ⋂ g ∈ F, {w : S | w.val g = z.val.val g} := by ext; simp
      rw [eq]
      exact isOpen_biInter_finset fun g _ => IsOpen.preimage (f := fun w : S => w.val g)
        ((continuous_apply g).comp continuous_subtypeVal) (isOpen_discrete ({z.val.val g} : Set L))
    rw [hw g hg]
    exact (mem g hg).2
  choose W wo wz wu wc using aux
  obtain ⟨F,cover⟩ := hu.1.isCompact.elim_finite_subcover W wo
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,wz _⟩)
  rw [show U = ⋃ i ∈ F, W i from Subset.antisymm cover
    (iUnion₂_subset fun i _ => wu i),preimage_iUnion]
  simp only [preimage_iUnion]
  exact h.someOf F _ wc

structure Factor (G : Type) [Group G] [MulAction G X] (C : Set X → Prop)
    (d : X → D) (Z : Type) [TopologicalSpace Z] [MulAction G Z] where
  e : X → Z
  dense : DenseRange e
  equiv : ∀ (g : G) x, e (g • x) = g • e x
  pull : ∀ U, IsClopen U → C (e ⁻¹' U)
  obs : Z → D
  lc : IsLocallyConstant obs
  agrees : ∀ x, obs (e x) = d x

theorem symbolic [Countable G] {d : X → D} (h : Law G C) (hd : Read C d) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : ZeroDimensionalSpace Z)
      (_ : MulAction G Z) (_ : ContinuousConstSMul G Z), Nonempty (Factor G C d Z) := by
  let L := range d
  let : Finite L := hd.1
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let r (x : X) (g : G) : L := rangeFactorization d (g⁻¹ • x)
  let sh (g : G) (v : G → L) (k : G) := v (g⁻¹ * k)
  have cs (g : G) : Continuous (sh g) := continuous_pi fun k => continuous_apply _
  have eq (g : G) (x : X) : r (g • x) = sh g (r x) := by
    funext k
    simp [r,sh,mul_smul]
  let S := closure (range r)
  let Z := ↥S
  have keep (g : G) : MapsTo (sh g) S S := by
    refine MapsTo.closure ?_ (cs g)
    rintro _ ⟨x,rfl⟩
    exact ⟨g • x,eq g x⟩
  let : MulAction G Z := {
    smul g z := ⟨sh g z.val,keep g z.property⟩
    one_smul z := Subtype.ext (show sh 1 z.val = z.val by funext; simp [sh])
    mul_smul g k z := Subtype.ext (show sh (g*k) z.val = sh g (sh k z.val) by
      funext; simp [sh,mul_assoc]) }
  let : ContinuousConstSMul G Z := ⟨fun g => ((cs g).comp continuous_subtypeVal).subtype_mk _⟩
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (isClosed_closure.isCompact : IsCompact S)
  let : MetricSpace Z := metrizableSpaceMetric Z
  let e (x : X) : Z := ⟨r x,subset_closure (mem_range_self _)⟩
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨e,?_,fun g x => Subtype.ext (eq g x),?_,fun z => (z.val 1).val,?_,?_⟩⟩
  · intro z
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← range_comp]
    exact z.property
  · apply cylinders e h
    intro g l
    rw [show {x | (e x).val g = l} = (g⁻¹ • ·) ⁻¹' {x | d x = l.val} from
      Set.ext fun _ => Subtype.ext_iff]
    exact h.shift _ (hd.2 _)
  · exact (IsLocallyConstant.of_discrete (Subtype.val : L → D)).comp_continuous
      ((continuous_apply (1 : G)).comp continuous_subtypeVal)
  intro x
  change d ((1 : G)⁻¹ • x) = d x
  simp

end Paper9.Cut
