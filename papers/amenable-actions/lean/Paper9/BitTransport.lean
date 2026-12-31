import Paper9.BitSpaceDefs
import Paper9.BitMask

/-! §9.6. The transformations of the visible-bit quotient.
Their lamp functions need not vanish on invisible bits. -/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace Paper9.Bits

variable {I Y H : Type} [Group H] [MulAction H Y] [MulAction H I] {U : I → Set Y}

def swap (g : H) (t : Y → I → ZMod 2) (y : Y) (z : I → ZMod 2) (i : I) :=
  t (g • y) i + z (g⁻¹ • i)

def transport (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)
    (g : H) (t : Y → I → ZMod 2) : Space U → Space U :=
  Quotient.lift (fun p => mk U (g • p.1,swap g t p.1 p.2)) (by
    rintro ⟨y,z⟩ ⟨y',z'⟩ ⟨e,h⟩
    change y = y' at e
    subst y'
    apply mk_eq.mpr
    refine ⟨rfl,fun i hi => ?_⟩
    have v : y ∈ U (g⁻¹ • i) := (hU g _ _).mp (by simpa using hi)
    exact congrArg (t (g • y) i + ·) (h _ v))

theorem transport_mk (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)
    (g : H) (t : Y → I → ZMod 2) (y z) :
    transport hU g t (mk U (y,z)) = mk U (g • y,swap g t y z) := rfl

variable [TopologicalSpace Y] [ContinuousConstSMul H Y]

theorem transport_cont (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)
    (g : H) {t : Y → I → ZMod 2} (lc : IsLocallyConstant t) :
    Continuous (transport hU g t) := by
  rw [(isQuotientMap_mk U).continuous_iff]
  have f : Continuous (fun p : Y × (I → ZMod 2) => g • p.1) :=
    (continuous_const_smul g).comp continuous_fst
  have s : Continuous (fun p : Y × (I → ZMod 2) => swap g t p.1 p.2) := by
    apply continuous_pi
    intro i
    have a : Continuous (fun p : Y × (I → ZMod 2) => t (g • p.1) i) :=
      (continuous_apply i).comp (lc.continuous.comp f)
    have b : Continuous (fun p : Y × (I → ZMod 2) => p.2 (g⁻¹ • i)) :=
      (continuous_apply _).comp continuous_snd
    exact (continuous_of_discreteTopology (f := fun p : ZMod 2 × ZMod 2 => p.1 + p.2)).comp
      (a.prodMk b)
  exact (isQuotientMap_mk U).continuous.comp (f.prodMk s)

end Paper9.Bits
