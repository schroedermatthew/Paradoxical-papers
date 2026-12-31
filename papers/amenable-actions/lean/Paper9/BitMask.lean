import Paper9.StabilizerPriority
import Paper9.EmbedDimension
import Mathlib.Topology.ClopenBox

/-! §9.6. Finite clopen masks, exhausted on the active bits and
enlarged to cover all possible moves of each bounded selector. -/

open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Bits
open Embed

variable {I Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [MulAction H I]
  [ContinuousConstSMul H Y] {U : I → Set Y}

structure Mask (U : I → Set Y) [TopologicalSpace Y] where
  val : Y → Finset I
  lc : IsLocallyConstant val
  sub : ∀ y, ∀ i ∈ val y, y ∈ U i

def Mask.move (m : Mask U) (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)
    (F : Finset H) : Mask U where
  val y := F.biUnion fun h => (m.val (h⁻¹ • y)).image (h • ·)
  lc := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have a : ∀ᶠ z in 𝓝 y, ∀ h ∈ F, m.val (h⁻¹ • z) = m.val (h⁻¹ • y) :=
      F.eventually_all.mpr fun h _ => (continuous_const_smul h⁻¹).continuousAt.eventually
        (m.lc.eventually_eq _)
    filter_upwards [a] with z hz
    exact Finset.biUnion_congr rfl fun h hh => by rw [hz h hh]
  sub := by
    intro y i hi
    obtain ⟨h,_,a⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp a
    simpa using (hU h j _).mpr (m.sub _ _ hj)

theorem exhaust [T2Space Y] [CompactSpace Y] [TotallyDisconnectedSpace Y]
    [SecondCountableTopology Y] [Countable I] (op : ∀ i, IsOpen (U i)) :
    ∃ m : ℕ → Mask U, ∀ y i, y ∈ U i → ∀ᶠ n in atTop, i ∈ (m n).val y := by
  have : Countable (Clopens Y) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let J := {j : I × Clopens Y // (j.2 : Set Y) ⊆ U j.1}
  let v (n : ℕ) (y : Y) := ((seg (S := J) n).filter
    (fun j => y ∈ j.val.2)).image (fun j => j.val.1)
  have lc (n) : IsLocallyConstant (v n) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have a : ∀ᶠ z in 𝓝 y, ∀ j ∈ seg (S := J) n, z ∈ j.val.2 ↔ y ∈ j.val.2 := by
      apply (seg (S := J) n).eventually_all.mpr
      intro j _
      by_cases h : y ∈ j.val.2
      · filter_upwards [j.val.2.isClopen.2.mem_nhds h] with z hz
        exact iff_of_true hz h
      filter_upwards [j.val.2.isClopen.1.isOpen_compl.mem_nhds h] with z hz
      exact iff_of_false hz h
    filter_upwards [a] with z hz
    unfold v
    rw [Finset.filter_congr hz]
  have sub (n y) : ∀ i ∈ v n y, y ∈ U i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact j.property (Finset.mem_filter.mp hj).2
  refine ⟨fun n => ⟨v n,lc n,sub n⟩,?_⟩
  intro y i h
  obtain ⟨V,c,hv,iV⟩ := exists_isClopen_mem_of_isOpen (op i) h
  let j : J := ⟨(i,⟨V,c⟩),iV⟩
  filter_upwards [eventually_gt_atTop (idx j)] with n hn
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨mem_seg.mpr hn,hv⟩,rfl⟩

theorem label [T2Space Y] (free : Free H Y) {t : Y → Y} (ct : Continuous t)
    (bt : Bounded H t) : ∃ r : Y → H, IsLocallyConstant r ∧ ∀ y, r y • y = t y := by
  obtain ⟨F,h⟩ := bt
  choose r mem e using h
  refine ⟨r,?_,e⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have a : ∀ᶠ z in 𝓝 y, ∀ g ∈ F, g • z = t z → g = r y := by
    apply F.eventually_all.mpr
    intro g _
    by_cases eq : g = r y
    · exact Eventually.of_forall fun _ _ => eq
    have n : g • y ≠ t y := fun h => eq (free y (h.trans (e y).symm))
    filter_upwards [(isClosed_eq (continuous_const_smul g) ct).isOpen_compl.mem_nhds n]
      with z hz
    exact fun k => (hz k).elim
  exact a.mono fun z hz => hz _ (mem z) (e z)

end Paper9.Bits
