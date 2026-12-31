import Paper9.GermPull
import Mathlib.Topology.InductiveDimension.Classes

/-! §4.1. Compactness over compact subsets of the source. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

def ProperOver (r : X → X → Prop) : Prop :=
  ∀ K : Set X, IsCompact K → IsCompact {p : X × X | p.1 ∈ K ∧ r p.1 p.2}

class Tame.Proper (E : Tame X) : Prop where
  compact : ProperOver E.r

instance (E : Tame X) [CompactSpace X] [T2Space X] : E.Proper where
  compact _ hK := ((hK.isClosed.preimage continuous_fst).inter E.closed).isCompact

def saturation (E : Tame X) (s : Set X) := {x | ∃ y ∈ s, E.r x y}

variable [T2Space X] [LocallyCompactSpace X]

theorem ProperOver.closed {r : X → X → Prop} (h : ProperOver r) :
    IsClosed {p : X × X | r p.1 p.2} := by
  rw [isClosed_iff_frequently]
  intro p hp
  obtain ⟨K,hK,hpK⟩ := exists_compact_mem_nhds p.1
  exact ((isClosed_iff_frequently.mp (h K hK).isClosed p)
    ((hp.and_eventually (continuousAt_fst.eventually hpK)).mono (fun _ h => ⟨h.2,h.1⟩))).2

variable [E.Proper]

omit [LocallyCompactSpace X] [T2Space X] in
theorem compact_sat (hs : IsCompact s) : IsCompact (saturation E s) := by
  have eq : saturation E s = Prod.snd '' {p : X × X | p.1 ∈ s ∧ E.r p.1 p.2} := by
    ext x
    exact ⟨fun ⟨y,h,r⟩ => ⟨(y,x),⟨h,E.eqv.symm r⟩,rfl⟩,
      fun ⟨⟨a,b⟩,⟨h,r⟩,e⟩ => ⟨a,h,by change b = x at e; subst x; exact E.eqv.symm r⟩⟩
  rw [eq]
  exact (Tame.Proper.compact (E := E) s hs).image continuous_snd

theorem closed_sat (hs : IsClosed s) : IsClosed (saturation E s) := by
  rw [isClosed_iff_frequently]
  intro x h
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  have c := ((Tame.Proper.compact (E := E) K hK).inter_right
    (hs.preimage continuous_snd)).image continuous_fst
  have mem := isClosed_iff_frequently.mp c.isClosed x ((h.and_eventually hx).mono
    (fun y ⟨⟨z,hz,r⟩,hy⟩ => ⟨(y,z),⟨⟨hy,r⟩,hz⟩,rfl⟩))
  obtain ⟨⟨y,z⟩,⟨⟨_,r⟩,hz⟩,e⟩ := mem
  change y = x at e
  subst x
  exact ⟨z,hz,r⟩

theorem closed_move {f : X → X} (hf : Continuous f) (move : ∀ x, E.r x (f x)) :
    IsClosedMap f := by
  intro A hA
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨K,hK,hxK⟩ := exists_compact_mem_nhds x
  have c := (((compact_sat (E := E) hK).inter_right hA).image hf).isClosed
  apply image_mono inter_subset_right (isClosed_iff_frequently.mp c x ?_)
  exact (hx.and_eventually hxK).mono (by
    rintro _ ⟨⟨z,hz,rfl⟩,hm⟩
    exact ⟨z,⟨⟨_,hm,move z⟩,hz⟩,rfl⟩)

end Paper9.Germ
