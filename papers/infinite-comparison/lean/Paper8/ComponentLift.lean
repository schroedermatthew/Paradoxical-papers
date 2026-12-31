import Mathlib.Tactic.Group
import Paper8.Translates
import Paper8.Labels

/-! §4.3. Lift comparison from a clopen component. First pack one open
target in the component once for every member of its translating cover.
The same comparison inside the component then serves all members. -/

namespace Paper8

variable {G X Y : Type} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MetricSpace Y] [CompactSpace Y] [Infinite Y] (H : Subgroup G)
    [MulAction H Y] [ContinuousConstSMul H Y]

theorem lift_component (hm : MulAction.IsMinimal G X) (hmin : MulAction.IsMinimal H Y)
    (e : Y → X) (hc : Continuous e) (ho : IsOpenMap e) (hi : Function.Injective e)
    (he : ∀ (h : H) (y : Y), e (h • y) = (h:G) • e y)
    (F : Finset G) (cov : ∀ x : X, ∃ g : F, ∃ y, g.val • e y = x)
    (compare : ∀ O : Set Y, IsOpen O → O.Nonempty → Compares H O)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨a,ha⟩ := (minimal_iff_hits G X).mp hm (e y) V hv hne
  let W := (fun z => a • e z) ⁻¹' V
  have hw : IsOpen W := hv.preimage ((continuous_const_smul a).comp hc)
  let idx := Fintype.equivFin F
  obtain ⟨O,v,hO,hn,inside,apart⟩ := disjoint_translates ((minimal_iff_hits H Y).mp hmin)
    (Fintype.card F) hw (show W.Nonempty from ⟨y,ha⟩)
  obtain ⟨I,fin,U,d,opened,cover,dest,sep⟩ := compare O hO hn
  let B (p : F × I) := (fun z => p.1.val • e z) '' U p.2
  let m (p : F × I) : G := a * (v (idx p.1)).val * (d p.2).val * p.1.val⁻¹
  have moved (p : F × I) (z : Y) :
      m p • p.1.val • e z = a • e (v (idx p.1) • d p.2 • z) := by
    simp only [m,he,mul_smul,inv_smul_smul]
  refine ⟨F × I,inferInstance,B,m,?_,?_,?_,?_⟩
  · intro p
    exact ((isOpenMap_smul p.1.val).comp ho) _ (opened _)
  · intro x
    obtain ⟨g,z,rfl⟩ := cov x
    obtain ⟨i,hz⟩ := cover z
    exact ⟨(g,i),z,hz,rfl⟩
  · rintro p _ ⟨z,hz,rfl⟩
    rw [moved]
    exact inside _ _ (dest _ _ hz)
  · rintro p q _ _ ⟨z,hz,rfl⟩ ⟨t,ht,rfl⟩ eq
    rw [moved,moved] at eq
    have h := hi (smul_left_cancel _ eq)
    have same := apart _ _ _ _ (dest _ _ hz) (dest _ _ ht) h
    rw [same] at h
    exact Prod.ext (idx.injective same) (sep _ _ _ _ hz ht (smul_left_cancel _ h))

end Paper8
