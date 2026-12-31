import Paper9.BitSame
import Mathlib.Dynamics.Minimal

/-! §9.6. Finite bit changes are dense on each fiber. -/

open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Bits
open Embed

variable {I Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [MulAction H I]
  [ContinuousConstSMul H Y] {U : I → Set Y}
  (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)

theorem fiber_dense (x w : Space U) (h : base x = base w) :
    w ∈ closure (MulAction.orbit (Gamma hU) x) := by
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  obtain ⟨⟨y',z'⟩,rfl⟩ := mk_surjective U w
  change y = y' at h
  subst y'
  let v (F : Finset I) (i : I) := if i ∈ F then z' i else z i
  have a : Tendsto v atTop (𝓝 z') := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with F hF
    simp [v,show i ∈ F from hF (Finset.mem_singleton_self _)]
  have m : Continuous (fun u => mk U (y,u)) :=
    (isQuotientMap_mk U).continuous.comp (continuous_const.prodMk continuous_id)
  apply mem_closure_of_tendsto ((m.tendsto z').comp a)
  exact Eventually.of_forall fun F => finite_edit hU y z (v F) F fun i hi => by simp [v,hi]

theorem minimal (hm : MulAction.IsMinimal H Y) : MulAction.IsMinimal (Gamma hU) (Space U) := by
  constructor
  intro x
  rw [dense_iff_inter_open]
  intro V op ne
  obtain ⟨_,⟨g,rfl⟩,w,hw,e⟩ := (hm.dense_orbit (base x)).exists_mem_open
    (isOpenMap_base U _ op) (ne.image _)
  have eq : base (shift hU g • x) = base w := by
    obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
    exact e.symm
  have b : MulAction.orbit (Gamma hU) (shift hU g • x) ⊆ MulAction.orbit (Gamma hU) x :=
    fun _ h => orbit_trans (gamma_shift hU g x) h
  exact mem_closure_iff.mp (closure_mono b (fiber_dense hU _ _ eq)) V op hw

theorem minimalK [ZeroDimensionalSpace Y] (hm : MulAction.IsMinimal H Y)
    (op : ∀ i, IsOpen (U i)) : MulAction.IsMinimal (K hU) (Space U) := by
  refine ⟨fun x => ((minimal hU hm).dense_orbit x).mono ?_⟩
  intro y h
  exact (congrFun (congrFun (same hU op) x) y).mp h

end Paper9.Bits
