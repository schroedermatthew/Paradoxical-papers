import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.GDelta.MetrizableSpace
import Paper7.StoneModel

/-! # Paper 7, §2.3. Uniqueness of the point and a clopen basis -/

noncomputable section
open Set Function TopologicalSpace Topology Classical
namespace Paper7.Stone
variable (G : Type) [Group G] {K I : Type} [TopologicalSpace K] [MulAction G K]
    (s : I → Set K)

/-- It suffices to include the open basis among the coordinates. -/
def Separates {K I : Type} [TopologicalSpace K] (s : I → Set K) :=
  ∀ x y : K, x ≠ y → ∃ i, IsOpen (s i) ∧ x ∈ s i ∧ y ∉ closure (s i)

theorem separates_of_basis [T2Space K] {B : Set (Set K)} (hb : IsTopologicalBasis B)
    (inc : ∀ V ∈ B, ∃ i, s i = V) : Separates s := by
  intro x y ne
  obtain ⟨U,V,uo,vo,xu,yv,d⟩ := t2_separation ne
  obtain ⟨W,hw,xw,sub⟩ := hb.exists_subset_of_mem_open xu uo
  obtain ⟨i,hi⟩ := inc W hw
  refine ⟨i,hi.symm ▸ hb.isOpen hw,hi.symm ▸ xw,?_⟩
  rw [hi]
  have h : W ⊆ Vᶜ := fun _ hw => Set.disjoint_left.mp d (sub hw)
  exact fun e => closure_minimal h vo.isClosed_compl e yv

theorem bits_injective (sep : Separates s) : Injective (bits G s) := by
  intro u v eq
  apply Subtype.ext
  refine Prod.ext ?_ eq
  change proj G s u = proj G s v
  by_contra ne
  obtain ⟨i,op,hx,hy⟩ := sep _ _ ne
  let U := {z | bits G s z (i,1) = true}
  have cl : IsClopen U := (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply (i,1)).comp (continuous_bits G s))
  have hu : u ∈ U := by
    by_contra e
    obtain ⟨x,a,b⟩ := (dense G s).exists_mem_open
      ((op.preimage (continuous_proj G s)).inter cl.isClosed.isOpen_compl) ⟨u,hx,e⟩
    exact b ((bit G s i x).mpr a)
  have hv : v ∈ U := by
    change bits G s v (i,1) = true
    rw [← eq]
    exact hu
  obtain ⟨y,a,b⟩ := (dense G s).exists_mem_open
    ((isClosed_closure.isOpen_compl.preimage (continuous_proj G s)).inter cl.isOpen)
    (show ((proj G s ⁻¹' (closure (s i))ᶜ) ∩ U).Nonempty from ⟨v,hy,hv⟩)
  exact a (subset_closure ((bit G s i y).mp b))

variable [CompactSpace K]

theorem induced (sep : Separates s) : IsInducing (bits G s) :=
  ((continuous_bits G s).isClosedEmbedding (bits_injective G s sep)).isEmbedding.isInducing

theorem zero (sep : Separates s) : ZeroDimensionalSpace (Model G s) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    ((induced G s sep).isTopologicalBasis isTopologicalBasis_isClopen)
  rintro _ ⟨U,hu,rfl⟩
  exact IsClopen.preimage hu (continuous_bits G s)

end Paper7.Stone
