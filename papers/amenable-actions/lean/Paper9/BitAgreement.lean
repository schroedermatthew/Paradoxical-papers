import Paper9.BitErase

/-! §9.6. Lifting the bounded agreement maps. The finite masks
cover the source support even though the translating label varies. -/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace Paper9.Bits
open Embed

variable {I Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [MulAction H I]
  [ContinuousConstSMul H Y] {U : I → Set Y}
  (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)

def lift (r : Y → H) (x : Space U) := shift hU (r (base x)) • x

theorem lift_cont {r : Y → H} (lc : IsLocallyConstant r) :
    Continuous (lift hU r) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (continuous_const_smul (shift hU (r (base x)))).continuousAt.congr
  filter_upwards [(base_continuous U).continuousAt.eventually (lc.eventually_eq (base x))]
    with z hz
  simp only [lift,hz]

theorem lift_mk (r : Y → H) (y z) :
    lift hU r (mk U (y,z)) = mk U (r y • y,fun i => z ((r y)⁻¹ • i)) := shift_mk .. 

variable [CompactSpace Y]

theorem lift_bounded {r : Y → H} (lc : IsLocallyConstant r) (m : Mask U) :
    Embed.Bounded (K hU) (m.erase ∘ lift hU r) := by
  obtain ⟨A,h⟩ := m.bounded hU
  refine ⟨A.biUnion (fun k => lc.range_finite.toFinset.image (fun a => k * shift hU a)),?_⟩
  intro x
  obtain ⟨k,hk,e⟩ := h (lift hU r x)
  exact ⟨_,Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image_of_mem _
    (lc.range_finite.mem_toFinset.mpr (mem_range_self (base x)))⟩,(mul_smul _ _ _).trans e⟩

theorem agree_step (r : Y → H) (lc : IsLocallyConstant r) (m : Mask U)
    (k : K hU) (y : Y) (z : I → ZMod 2)
    (eq : r (k.move • y) * k.move = r y)
    (hit : ∀ i, k.lamp (k.move • y) i ≠ 0 → k.move⁻¹ • i ∈ m.val y) :
    let d := m.move hU lc.range_finite.toFinset
    d.erase (lift hU r (mk U (y,z))) = d.erase (lift hU r (k • mk U (y,z))) := by
  let d := m.move hU lc.range_finite.toFinset
  change d.erase _ = d.erase _
  rw [smul_mk,lift_mk,lift_mk,Mask.erase_mk,Mask.erase_mk,← mul_smul,eq]
  refine mk_eq.mpr ⟨rfl,fun i _ => ?_⟩
  let j := (r (k.move • y))⁻¹ • i
  have a : (r y)⁻¹ • i = k.move⁻¹ • j := by rw [← eq,mul_inv_rev,mul_smul]
  by_cases v : i ∈ d.val (r y • y)
  · simp [Mask.cut,v]
  have zero : k.lamp (k.move • y) j = 0 := by
    by_contra ne
    apply v
    have mem : (r y)⁻¹ • i ∈ m.val ((r y)⁻¹ • r y • y) := by
      rw [a,inv_smul_smul]
      exact hit j ne
    exact Finset.mem_biUnion.mpr ⟨r y,lc.range_finite.mem_toFinset.mpr (mem_range_self y),
      Finset.mem_image.mpr ⟨_,mem,smul_inv_smul _ _⟩⟩
  simp only [Mask.cut,ite_eq_right v,a,swap]
  rw [show k.lamp (k.move • y) ((r (k.move • y))⁻¹ • i) = 0 from zero,zero_add]

theorem agreement [T2Space Y] [TotallyDisconnectedSpace Y]
    [SecondCountableTopology Y] [Countable I]
    (op : ∀ i, IsOpen (U i)) (free : Free H Y) (a : Agreement H Y) :
    Agreement (K hU) (Space U) := by
  obtain ⟨t,c,b,h⟩ := a
  choose r lc e using fun n => label free (c n) (b n)
  obtain ⟨m,ex⟩ := exhaust op
  let d n := (m n).move hU (lc n).range_finite.toFinset
  refine ⟨fun n => (d n).erase ∘ lift hU (r n),
    fun n => (d n).erase_cont.comp (lift_cont hU (lc n)),
    fun n => lift_bounded hU (lc n) (d n),?_⟩
  rintro x _ ⟨k,rfl⟩
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  obtain ⟨n,hn⟩ := h y (k.move • y) ⟨k.move,rfl⟩
  apply eventually_atTop.mp
  have clear : ∀ᶠ j in atTop, ∀ i ∈ k.fin.toFinset,
      k.lamp (k.move • y) i ≠ 0 → k.move⁻¹ • i ∈ (m j).val y := by
    apply k.fin.toFinset.eventually_all.mpr
    intro i _
    by_cases nz : k.lamp (k.move • y) i ≠ 0
    · have u : y ∈ U (k.move⁻¹ • i) := (hU k.move _ y).mp
        (by simpa using k.sub (k.move • y) i nz)
      exact (ex _ _ u).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (nz h).elim
  filter_upwards [clear,eventually_ge_atTop n] with j hj nj
  apply agree_step hU (r j) (lc j) (m j) k y z
  · exact free y (by dsimp only; rw [mul_smul,e,e,hn _ nj])
  intro i nz
  exact hj i (k.fin.mem_toFinset.mpr ⟨_,nz⟩) nz

end Paper9.Bits
