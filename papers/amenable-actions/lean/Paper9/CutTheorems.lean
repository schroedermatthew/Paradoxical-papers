import Paper9.CutSelect
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.GroupTheory.Perm.Basic

/-! Theorems A and B(a), in the finite-sheet comparison formulation of
§2.1. A sheet permutation restricts on each source sheet to a chart.
Conversely any change i ↦ j is the restriction of the swap of i and j. -/
open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X I : Type} [Group G] [MulAction G X]

@[instance_reducible] def sheets (G X I : Type) [Group G] [MulAction G X] :
    MulAction (G × Equiv.Perm I) (X × I) where
  smul g x := (g.1 • x.1,g.2 x.2)
  one_smul _ := Prod.ext (one_smul G _) rfl
  mul_smul g k _ := Prod.ext (mul_smul g.1 k.1 _) rfl

scoped instance : MulAction (G × Equiv.Perm I) (X × I) := sheets G X I

lemma swap_sheet (g : G) (x : X) (i j : I) :
    (g, Equiv.swap i j) • (x,i) = (g • x,j) := Prod.ext rfl (Equiv.swap_apply_left _ _)

lemma measurable_law [MeasurableSpace X] [MeasurableConstSMul G X] :
    Law G (MeasurableSet : Set X → Prop) :=
  ⟨MeasurableSet.univ,fun a => a.compl,fun a b => a.inter b,
    fun g _ a => (measurable_const_smul g) a⟩

scoped instance [MeasurableSpace X] [MeasurableConstSMul G X] [Finite I]
    [MeasurableSpace I] [MeasurableSingletonClass I] :
    MeasurableConstSMul (G × Equiv.Perm I) (X × I) where
  measurable_const_smul g := ((measurable_const_smul g.1).comp measurable_fst).prodMk
    ((measurable_of_countable g.2).comp measurable_snd)

scoped instance [TopologicalSpace X] [ContinuousConstSMul G X]
    [TopologicalSpace I] [DiscreteTopology I] :
    ContinuousConstSMul (G × Equiv.Perm I) (X × I) where
  continuous_const_smul g := ((continuous_const_smul g.1).comp continuous_fst).prodMk
    (continuous_of_discreteTopology.comp continuous_snd)

theorem on_sheets (h : Amenable G) (I : Type) [Finite I] :
    Amenable (G × Equiv.Perm I) := by
  let := Fintype.ofFinite (Equiv.Perm I)
  exact h.prod _

end Paper9.Cut

namespace Paper9
open Cut
variable {G X : Type} [Group G] [Countable G] [MulAction G X]

theorem theoremA [MeasurableSpace X] [MeasurableConstSMul G X] (h : Amenable G)
    (I : Type) [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I] :
    AlmostUnperforated (G × Equiv.Perm I) (MeasurableSet : Set (X × I) → Prop) :=
  comparison (on_sheets h I) measurable_law

theorem theoremBa [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul G X]
    (h : Amenable G) (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I] :
    Unperforated (G × Equiv.Perm I) (X × I) := by
  intro A B a b n pos p
  exact clopen_packs.mp
    (comparison (on_sheets h I) clopen_law A B a b n pos (clopen_packs.mpr p))

end Paper9
