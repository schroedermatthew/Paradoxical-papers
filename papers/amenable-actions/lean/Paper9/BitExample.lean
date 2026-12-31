import Paper9.BitHaar
import Paper9.BitWreathIso

/-! §9.6. A minimal binary lamplighter action with the orbits of
one homeomorphism, violating both fixed-set conditions. -/

open Set MeasureTheory
noncomputable section
namespace Paper9.Bits
open Embed OrbitG

variable {G Y : Type} [Group G] [MetricSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

def domains (G : Type) [Group G] [MulAction G Y] (D : Set Y) (i : G) : Set Y :=
  (fun y => i⁻¹ • y) ⁻¹' D

lemma domains_open {D : Set Y} (o : IsOpen D) (i : G) : IsOpen (domains G D i) :=
  o.preimage (continuous_const_smul i⁻¹)

omit [MetricSpace Y] [ContinuousConstSMul G Y] in
lemma domains_eq (D : Set Y) (g i : G) (y : Y) :
    g • y ∈ domains G D (g • i) ↔ y ∈ domains G D i := by
  simp [domains,mul_smul]

variable [CompactSpace Y] [Nonempty Y] [PerfectSpace Y] [TotallyDisconnectedSpace Y]
  [Countable G] [Infinite G] [IsCyclic G] [MeasurableSpace Y] [BorelSpace Y]

omit [PerfectSpace Y] in
theorem bit_failure (D : Set Y) (o : IsOpen D) (d : Dense D)
    (ν : Measure Y) [IsProbabilityMeasure ν] [SMulInvariantMeasure G Y ν] (pos : ν Dᶜ ≠ 0) :
    let U := domains G D
    let := metric (domains_open (G := G) o)
    let := borel (Space U)
    let Γ := Gamma (domains_eq (G := G) D)
    ¬ Tower.Boundary Γ (Space U) ∧ ¬ ConditionN Γ (Space U) := by
  let U := domains G D
  let op : ∀ i, IsOpen (U i) := domains_open o
  let := metric op
  let := borel (Space U)
  have : BorelSpace (Space U) := ⟨rfl⟩
  let hU := domains_eq (G := G) D
  let Γ := Gamma hU
  obtain ⟨μ,hμ,hi,pull⟩ := invariant_lift hU ν
  have eq : U 1 = D := by ext; simp [U,domains]
  have w : μ (base ⁻¹' (U 1)ᶜ) ≠ 0 := by
    rw [eq,pull _ o.measurableSet.compl]
    exact pos
  have ne (i : G) : (U i).Nonempty := by
    obtain ⟨z,hz⟩ := d.nonempty
    exact ⟨i • z,by simpa [U,domains] using hz⟩
  refine ⟨?_,obstruction hU op ne μ w⟩
  intro b
  have e := b μ hμ hi (click hU 1)
  have cl : IsClosed (base ⁻¹' (U 1)ᶜ : Set (Space U)) :=
    ((op 1).isClosed_compl).preimage (base_continuous U)
  rw [click_fix,cl.frontier_eq,← (isOpenMap_base U).preimage_interior_eq_interior_preimage
    (base_continuous U),show interior (U 1)ᶜ = ∅ by rw [eq,d.interior_compl],
    preimage_empty,sdiff_empty] at e
  exact w e

abbrev Z := Multiplicative ℤ

local instance : Countable Z := Countable.of_equiv ℤ Multiplicative.ofAdd
local instance : Infinite Z := Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

theorem example34 [MulAction Z Y] [ContinuousConstSMul Z Y]
    (hm : MulAction.IsMinimal Z Y) (ν : Measure Y)
    [IsProbabilityMeasure ν] [SMulInvariantMeasure Z Y ν] :
    ∃ (D : Set Y) (o : IsOpen D), Dense D ∧ ν Dᶜ ≠ 0 ∧
      let U := domains Z D
      let := metric (domains_open (G := Z) o)
      let := borel (Space U)
      let Γ := Gamma (domains_eq (G := Z) D)
      Nonempty (W Z ≃* Γ) ∧ MulAction.IsMinimal Γ (Space U) ∧
      SingleHomeomorphism (Orbit Γ (X := Space U)) ∧
      ¬ Tower.Boundary Γ (Space U) ∧ ¬ ConditionN Γ (Space U) := by
  obtain ⟨D,o,d,pos⟩ := dense_small hm ν
  have free := cyclic_free hm
  let hU := domains_eq (G := Z) D
  have ne (i : Z) : (domains Z D i).Nonempty := by
    obtain ⟨z,hz⟩ := d.nonempty
    exact ⟨i • z,by simpa [domains] using hz⟩
  obtain ⟨a,b⟩ := proposition34_local' (local_virtually_abelian (⊤ : Subgroup Z)) hm free
    (domains_open o) hU
  exact ⟨D,o,d,pos,wreath hU free ne,a,b,bit_failure D o d ν pos⟩

end Paper9.Bits
