import Paper9.EmbedDefs
import Paper9.AFHomeomorphism
import Mathlib.Dynamics.Minimal
import Mathlib.Topology.MetricSpace.Basic

/-! §9.5. The return action on a clopen component. -/
open Set Topology Filter
namespace Paper9.OrbitG
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]
    {J : Subgroup G} {V : Set X}

structure Component (J : Subgroup G) (V : Set X) : Prop where
  cl : IsClopen V
  ne : V.Nonempty
  ret : ∀ g : G, ∀ x ∈ V, g • x ∈ V ↔ g ∈ J

namespace Component
@[instance_reducible] def action (c : Component J V) : MulAction J V where
  smul g x := ⟨g.val • x.val,(c.ret _ _ x.property).mpr g.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g.val h.val x.val)

variable (c : Component J V)

lemma continuous [ContinuousConstSMul G X] : let := c.action; ContinuousConstSMul J V := by
  let := c.action
  exact ⟨fun g => ((continuous_const_smul g.val).comp continuous_subtypeVal).subtype_mk _⟩

lemma minimal (hm : MulAction.IsMinimal G X) : let := c.action; MulAction.IsMinimal J V := by
  let := c.action
  constructor
  intro x
  rw [dense_iff_inter_open]
  intro U o ne
  have v := c.cl.isOpen.isOpenMap_subtypeVal U o
  obtain ⟨_,⟨g,rfl⟩,y,hy,e⟩ := (hm.dense_orbit x.val).exists_mem_open v (ne.image _)
  change y.val = g • x.val at e
  have m : g ∈ J := (c.ret _ _ x.property).mp (e ▸ y.property)
  exact ⟨y,hy,⟨⟨g,m⟩,Subtype.ext e.symm⟩⟩

include c in
lemma perfect [PerfectSpace X] : PerfectSpace V := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  intro x
  by_contra h
  have z : IsOpen ({x} : Set V) := (isOpen_singleton_iff_punctured_nhds _).mpr
    (not_neBot.mp h)
  have v := c.cl.isOpen.isOpenMap_subtypeVal _ z
  rw [image_singleton] at v
  exact infinite_of_mem_nhds x.val (v.mem_nhds (mem_singleton _)) (finite_singleton _)

end Component
end Paper9.OrbitG
