import Paper9.BitExample

/-! Two ancillary group statements from the closing example.
The obstruction itself already follows by considering just one
flip and one generator of the shift subgroup. -/

open Set Paper8
open scoped Classical
noncomputable section
namespace Paper9.Bits

variable {G Y : Type} [Group G]

theorem wreath_no_finite [Infinite G] (N : Subgroup (W G)) [N.Normal] [Finite N] :
    N = ⊥ := by
  have fs : (⋃ w : N, Function.mulSupport w.val.left.val).Finite :=
    Set.finite_iUnion fun w => w.val.left.property
  have zero (w : W G) (h : w ∈ N) : w.left = 1 := by
    apply Subtype.ext
    funext i
    change w.left.val i = 1
    by_contra a
    apply infinite_univ (α := G)
    apply fs.subset
    intro x _
    let g := x*i⁻¹
    let s : G →* W G := SemidirectProduct.inr
    let u : N := ⟨s g*w*(s g)⁻¹,Subgroup.Normal.conj_mem _ h _⟩
    refine mem_iUnion.mpr ⟨u,?_⟩
    change (s g*w*(s g)⁻¹).left.val x ≠ 1
    rw [← map_inv]
    change 1 * w.left.val (g⁻¹*x) * 1 ≠ 1
    simpa [g,mul_assoc] using a
  apply le_bot_iff.mp
  intro w h
  have l := zero _ h
  have r : w.right = 1 := by
    by_contra ne
    have aux := zero _ (Subgroup.Normal.conj_mem _ h (single (1 : G)))
    have e := congrArg (fun v => v.left.val (1 : G))
      (show single (1 : G) * w = (single (1 : G) * w * (single (1 : G))⁻¹) * single (1 : G) by group)
    change (single (1 : G)).left.val 1 * w.left.val ((1 : G)⁻¹ * 1) =
      (single (1 : G) * w * (single (1 : G))⁻¹).left.val 1 *
      (single (1 : G)).left.val ((single (1 : G) * w * (single (1 : G))⁻¹).right⁻¹ * 1) at e
    have k : (single (1 : G) * w * (single (1 : G))⁻¹).right = w.right := by
      simp [single]
    rw [aux,l,k] at e
    have d := congrArg Multiplicative.toAdd e
    simp [single,ne] at d
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext l r)

variable [MetricSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {U : G → Set Y} (hU : ∀ (g : G) i y, g • y ∈ U (g • i) ↔ y ∈ U i)

theorem gamma_fg [IsCyclic G] : IsMulFG (Gamma hU) := by
  obtain ⟨g,h⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  let T : Finset (Gamma hU) := {jumps hU g,click hU 1}
  let D := Subgroup.closure (T : Set (Gamma hU))
  have moves (a : G) : jump hU a ∈ D := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (show a ∈ Subgroup.zpowers g by rw [h]; trivial)
    change jumps hU _ ∈ _
    rw [map_zpow]
    exact D.zpow_mem (Subgroup.subset_closure (show jumps hU g ∈ T by simp [T])) _
  have clicks (a : G) : click hU a ∈ D := by
    have e := D.mul_mem (D.mul_mem (moves a)
      (Subgroup.subset_closure (show click hU 1 ∈ T by simp [T]))) (D.inv_mem (moves a))
    rwa [conj_jump,mul_one] at e
  have sub : Gamma hU ≤ D.map (Gamma hU).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨i,rfl⟩|⟨a,rfl⟩)
    · exact ⟨_,clicks i,rfl⟩
    exact ⟨_,moves a,rfl⟩
  apply Group.isMulFG_iff.mpr
  refine ⟨T,(Subgroup.eq_top_iff' _).mpr (fun w => ?_)⟩
  obtain ⟨v,hv,e⟩ := sub w.property
  exact (Subtype.ext e : v = w) ▸ hv

end Paper9.Bits
