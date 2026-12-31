import Paper9.BitGroup
import Paper9.MeanGroups
import Mathlib.Topology.ClopenBox
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Prod

/-! Countable clopen codes for the masks and amenability of the extension. -/
open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Bits.K

variable {H I Y : Type} [Group H] [TopologicalSpace Y] [MulAction H Y] [MulAction H I]
  {U : I → Set Y}
  {hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i}

def fiber (a : K hU) (i : I) (b : ZMod 2) : Clopens Y :=
  ⟨{y | a.lamp y i = b},(a.lc.comp (fun t => t i)).isClopen_fiber b⟩

def record (a : K hU) : Finset (I × ZMod 2 × Clopens Y) :=
  (a.fin.toFinset ×ˢ Finset.univ).image (fun p => (p.1,p.2,a.fiber p.1 p.2))

lemma read {a b : K hU} (e : a.record = b.record) (y : Y) (i : I)
    (ne : a.lamp y i ≠ 0) : b.lamp y i = a.lamp y i := by
  have mem : (i,a.lamp y i,a.fiber i (a.lamp y i)) ∈ b.record := by
    rw [← e]
    exact Finset.mem_image.mpr ⟨(i,a.lamp y i),Finset.mem_product.mpr
      ⟨a.fin.mem_toFinset.mpr ⟨y,ne⟩,Finset.mem_univ _⟩,rfl⟩
  obtain ⟨⟨j,c⟩,_,he⟩ := Finset.mem_image.mp mem
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,hf⟩ := he
  change y ∈ b.fiber _ _
  rw [hf]
  exact rfl

instance [Countable H] [Countable I] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [SecondCountableTopology Y] : Countable (K hU) := by
  have : Countable (Clopens Y) := Clopens.countable_iff_secondCountable.mpr inferInstance
  apply Function.Injective.countable (f := fun a : K hU => (a.move,a.record))
  intro a b eq
  obtain ⟨m,e⟩ := Prod.mk.inj eq
  refine K.ext m (funext fun y => funext fun i => ?_)
  by_cases h : a.lamp y i = 0
  · by_cases k : b.lamp y i = 0
    · exact h.trans k.symm
    exact read e.symm y i k
  exact (read e y i h).symm

variable [ContinuousConstSMul H Y]

theorem amenable (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)
    (ha : Amenable H) : Amenable (K hU) := by
  let f : K hU →* H := ⟨⟨K.move,rfl⟩,fun _ _ => rfl⟩
  have sur : Function.Surjective f := fun h =>
    ⟨⟨h,fun _ _ => 0,IsLocallyConstant.const _,by simp,by simp⟩,rfl⟩
  refine Amenable.extension f.ker ?_
    (Amenable.transport (QuotientGroup.quotientKerEquivOfSurjective f sur).symm ha)
  let : CommGroup f.ker := { (inferInstance : Group f.ker) with
    mul_comm := by
      intro a b
      have ma : a.val.move = 1 := a.property
      have mb : b.val.move = 1 := b.property
      apply Subtype.ext
      change a.val * b.val = b.val * a.val
      ext <;> simp [ma,mb,add_comm] }
  exact Amenable.comm f.ker

end Paper9.Bits.K
