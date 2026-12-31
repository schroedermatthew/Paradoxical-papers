import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Metrizable.Urysohn
import Paper7.FreeColors

/-! # Paper 7, §7.5. Closing the graph of the color names -/

noncomputable section
open Function Set TopologicalSpace Topology Filter
namespace Paper7.Extension

structure Data (G Y Z : Type) [Group G] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z] where
  j : Y → Z
  emb : IsEmbedding j
  eqv : ∀ (g : G) x, j (g • x) = g • j x
  code : G → Y → Color
  cont : ∀ g, Continuous (code g)
  separates : ∀ g : G, g ≠ 1 → ∀ y, code g y ≠ code g (g • y)

variable {G Y Z : Type} [Group G] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z]

theorem make [SecondCountableTopology Y] [ZeroDimensionalSpace Y] [T1Space Y] [Nonempty Y]
    [ContinuousConstSMul G Y] (j : Y → Z) (hj : IsEmbedding j) (he : ∀ g : G, ∀ y, j (g • y) = g • j y)
    (free : ∀ g : G, g ≠ 1 → ∀ y : Y, g • y ≠ y) :
    ∃ A : Data G Y Z, A.j = j := by
  have c (g : G) : ∃ l : Y → Color, Continuous l ∧ (g ≠ 1 → ∀ y, l y ≠ l (g • y)) := by
    by_cases e : g = 1
    · exact ⟨fun _ => (false,false),continuous_const,fun ne => (ne e).elim⟩
    obtain ⟨l,a,b⟩ := separate (Homeomorph.smul g) (free g e)
    exact ⟨l,a,fun _ => b⟩
  choose l a b using c
  exact ⟨⟨j,hj,he,l,a,b⟩,rfl⟩

namespace Data
variable (A : Data G Y Z)

def graph (y : Y) : Z × (G → G → Color) :=
  (A.j y,fun g v => A.code g (v⁻¹ • y))

abbrev K := ↥(closure (range A.graph))

def lift (y : Y) : A.K := ⟨A.graph y,subset_closure (mem_range_self y)⟩
def proj (x : A.K) : Z := x.val.1

instance [Nonempty Y] : Nonempty A.K := ⟨A.lift (Classical.arbitrary Y)⟩
instance [Countable G] [MetrizableSpace Z] : MetrizableSpace A.K :=
  MetrizableSpace.subtype _
instance [CompactSpace Z] : CompactSpace A.K :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact
instance [ZeroDimensionalSpace Z] [CompactSpace Z] [T2Space Z] : ZeroDimensionalSpace A.K :=
  by
    let : TotallyDisconnectedSpace A.K :=
      inferInstanceAs (TotallyDisconnectedSpace {x // x ∈ closure (range A.graph)})
    infer_instance

theorem continuous_proj : Continuous A.proj := continuous_subtypeVal.fst

theorem continuous_graph [ContinuousConstSMul G Y] : Continuous A.graph :=
  A.emb.continuous.prodMk (continuous_pi fun g =>
    continuous_pi fun v => (A.cont g).comp (continuous_const_smul v⁻¹))

theorem continuous_lift [ContinuousConstSMul G Y] : Continuous A.lift :=
  A.continuous_graph.subtype_mk _

theorem dense_lift : DenseRange A.lift := by
  intro x
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  exact x.property

def shift (g : G) (x : Z × (G → G → Color)) : Z × (G → G → Color) :=
  (g • x.1, fun w v => x.2 w (g⁻¹*v))

theorem continuous_shift [ContinuousConstSMul G Z] (g : G) :
    Continuous (shift (Z := Z) g) :=
  ((continuous_const_smul g).comp continuous_fst).prodMk (continuous_pi fun w =>
    continuous_pi fun v => (continuous_apply (g⁻¹*v)).comp ((continuous_apply w).comp continuous_snd))

theorem shift_graph (g : G) (y : Y) : shift g (A.graph y) = A.graph (g • y) := by
  simp [shift,graph,A.eqv,mul_smul]

variable [ContinuousConstSMul G Z]
instance : MulAction G A.K where
  smul g x := ⟨shift g x.val,(show MapsTo (shift g) (range A.graph) (range A.graph) from by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,(A.shift_graph g y).symm⟩).closure (continuous_shift g) x.property⟩
  one_smul x := Subtype.ext (show shift (1 : G) x.val = x.val by simp [shift])
  mul_smul g h x := Subtype.ext (show shift (g*h) x.val = shift g (shift h x.val) by
    simp [shift,mul_smul,mul_assoc])

instance : ContinuousConstSMul G A.K where
  continuous_const_smul g := ((continuous_shift g).comp continuous_subtypeVal).subtype_mk _

theorem proj_smul (g : G) (x : A.K) : A.proj (g • x) = g • A.proj x := rfl
theorem lift_smul (g : G) (y : Y) : A.lift (g • y) = g • A.lift y :=
  Subtype.ext (A.shift_graph g y).symm

end Data
end Paper7.Extension
