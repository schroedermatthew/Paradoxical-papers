import Paper9.BitTransport
import Paper9.BitGroup

/-! §9.6. The auxiliary action has clopen fixed sets. -/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace Paper9.Bits
open Embed

variable {I Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [MulAction H I]
  [ContinuousConstSMul H Y] {U : I → Set Y}
  {hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i}

instance : MulAction (K hU) (Space U) where
  smul k := transport hU k.move k.lamp
  one_smul x := by
    obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
    change transport hU (1 : K hU).move (1 : K hU).lamp (mk U (y,z)) = _
    rw [transport_mk]
    apply mk_eq.mpr
    simp [swap]
  mul_smul a b x := by
    obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
    change transport hU (a*b).move (a*b).lamp (mk U (y,z)) =
      transport hU a.move a.lamp (transport hU b.move b.lamp (mk U (y,z)))
    rw [transport_mk,transport_mk,transport_mk]
    apply mk_eq.mpr
    simp [swap,mul_smul,add_assoc]

instance : ContinuousConstSMul (K hU) (Space U) :=
  ⟨fun k => transport_cont hU _ k.lc⟩

lemma smul_mk (k : K hU) (y z) :
    k • mk U (y,z) = mk U (k.move • y,swap k.move k.lamp y z) := rfl

theorem fixed_iff (free : Free H Y) (k : K hU) (x : Space U) :
    k • x = x ↔ k.move = 1 ∧ k.lamp (base x) = 0 := by
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  rw [smul_mk,mk_eq]
  constructor
  · rintro ⟨e,h⟩
    have t : k.move = 1 := free y (e.trans (one_smul _ _).symm)
    refine ⟨t,funext fun i => ?_⟩
    change k.lamp y i = 0
    by_contra ne
    have a := h i (e.symm ▸ k.sub y i ne)
    exact ne (by simpa [swap,t] using a)
  rintro ⟨e,h⟩
  change k.lamp y = 0 at h
  simp [swap,e,h]

theorem fixed_clopen (free : Free H Y) (k : K hU) :
    IsClopen {x : Space U | k • x = x} := by
  simp only [fixed_iff free k]
  by_cases e : k.move = 1
  · simp only [e,true_and]
    exact (k.lc.isClopen_fiber 0).preimage (base_continuous U)
  simpa [e] using (isClopen_empty : IsClopen (∅ : Set (Space U)))

def shift (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i) (g : H) : K hU :=
  ⟨g,fun _ _ => 0,IsLocallyConstant.const _,by simp,by simp⟩

lemma shift_mk (g : H) (y z) :
    shift hU g • mk U (y,z) = mk U (g • y,fun i => z (g⁻¹ • i)) := by
  rw [smul_mk]
  exact mk_eq.mpr ⟨rfl,fun _ _ => zero_add _⟩

end Paper9.Bits
