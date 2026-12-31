import Paper6.BaseInput
import Paper6.BaseRound

/-! # The quantitative bounds on the three kinds of tests, §3 -/

namespace Paper6.Base
open Set Topology TopologicalSpace Paper5 Paper5.Insert Paper5.AmenableModel
variable {Γ I : Type} [Group Γ] [Fintype I]

/-- (3)–(4) for the specified layer i = (F,m). The bound 1/(m+1)
works at every vertex. The layer constructed in Paper 5 records this
estimate as strict admissibility for every positive amount of slack. -/
theorem equation3_4 {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [ZeroDimensionalSpace K] [MulAction Γ K] [ContinuousConstSMul Γ K]
    (h : TopologicallyAmenable Γ K) (i : Index Γ) :
    ∃ a : C(K,DiscreteValue Γ), (range a).Finite ∧ (∀ x, (a x).val.IsProb) ∧
      (∀ s ∈ i.1, ∀ x, ‖(a (s • x)).val - LOne.move s (a x).val‖ ≤ bound i) ∧
      ∀ x (v : Γ), ∀ s ∈ i.1,
        ‖(a ((v*s⁻¹)⁻¹ • x)).val - LOne.move s (a (v⁻¹ • x)).val‖ ≤ bound i := by
  obtain ⟨L,tests,scale,f,hf,inside⟩ := Layer.from_action h i
  let a : C(K,DiscreteValue Γ) := ⟨fun x => f x 1,(Field.at_site 1).comp f.continuous⟩
  have prob (x : K) := L.prob _ ((inside 1 one_pos x).1 1)
  have edge (s : Γ) (hs : s ∈ i.1) (x : K) :
      ‖(a (s • x)).val - LOne.move s (a x).val‖ ≤ bound i := by
    change ‖(f (s • x) 1).val - LOne.move s (f x 1).val‖ ≤ _
    rw [hf,← scale]
    change ‖(f x (s⁻¹ * 1)).val - _‖ ≤ _
    rw [mul_one,← one_mul s⁻¹]
    let d := ‖(f x (1 * s⁻¹)).val - LOne.move s (f x 1).val‖
    by_contra! large
    have pos : 0 < d / L.δ - 1 := sub_pos.mpr ((one_lt_div L.pos).mpr large)
    obtain ⟨_,b,hb,e⟩ := inside _ pos x
    have hi : d ≤ b := e 1 s (by rwa [tests])
    rw [add_sub_cancel,div_mul_cancel₀ _ L.pos.ne'] at hb
    exact hi.not_gt hb
  refine ⟨a,(isCompact_range a.continuous).finite_of_discrete,
    prob,edge,fun x v s hs => ?_⟩
  rw [mul_inv_rev,inv_inv,mul_smul]
  exact edge s hs _

/-- (7). Inserting the translate by g on a ramp of slope at most 1/N,
with the box split into unit intervals, costs at most |I|/N. -/
theorem equation7 (s : I → Γ) (p q : Grid Γ I) (g : Γ)
    (θ : Γ → ℝ) (hθ : ∀ v, θ v ∈ Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) (hedge : ∀ v i, |θ (v * (s i)⁻¹) - θ v| ≤ 1 / (N : ℝ)) (v : Γ) :
    min (div s p (g⁻¹ * v)) (div s q v) - (Fintype.card I : ℝ) / N ≤
      div s (fun w => mix (θ w) (hθ w) (p (g⁻¹*w)) (q w)) v := by
  rw [← mul_one_div]
  apply estimate s p q _ v (g⁻¹*v) (hθ v) (by positivity) rfl
  intro i
  refine ⟨_,hθ _,hedge _ i,?_⟩
  rw [mul_assoc]

/-- (8). Every occupied open test can be imposed with a common finite
list of translations, leaving all source inequalities valid. -/
theorem equation8 [Countable Γ] [Infinite Γ]
    (s : I → Γ) (L : Index Γ → Layer Γ)
    {W : Type} [TopologicalSpace W] [MulAction Γ W]
    (i : Stage Γ (Inputs Γ I) W (valid s L))
    (O : Set W) (ho : IsOpen O) (h : (O ∩ closure (i.f '' valid s L i.r)).Nonempty) :
    ∃ T : C(Inputs Γ I,Inputs Γ I),
      (∀ (g : Γ) x, T (g • x) = g • T x) ∧ MapsTo T (valid s L (i.r/2)) (valid s L i.r) ∧
        ∃ H : Finset Γ, ∀ x ∈ valid s L (i.r/2), ∃ g ∈ H, g⁻¹ • i.f (T x) ∈ O := by
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨_,hv,w,hw,rfl⟩ := mem_closure_iff.mp hx' O ho hx
  obtain ⟨T,he,hm,H,hH⟩ := returns_half s L i.r i.pos _
    (ho.preimage i.f.continuous) ⟨w,hv,hw⟩
  refine ⟨T,he,hm,H,fun y hy => ?_⟩
  obtain ⟨g,hg,hy'⟩ := hH y hy
  exact ⟨g,hg,by rw [← i.eqv]; exact hy'⟩

end Paper6.Base
