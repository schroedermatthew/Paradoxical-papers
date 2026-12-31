import Paper4.FourPosition
import Paper4.Lemma12

/-!
# Paper 4: few marks near each other in dimension four (the last part of Lemma 12)

The data approach data in general position. Then short words separate the points near a mark, and at most three marks can be reached
from a mark by short words.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

variable {a : ℕ} {Ω : Type*} {𝓕 : Filter Ω} {D : Ω → FourData a} {V : FourLetter a → 𝔽 ≃ₗᵢ[ℝ] 𝔽} {w₀ e₀ d₀ : 𝔽} {r : ℝ} {S : Set 𝔽}
  {G G' : Set (FreeGroup (FourLetter a))}

/-- The limit of marks lies on the sphere and is perpendicular to `e₀`. -/
theorem FourSettles.mark {𝓤 : Filter Ω} [𝓤.NeBot] (h : FourSettles 𝓤 D V w₀ e₀ d₀) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖)
    (hr : 0 < r) {y : Ω → 𝔽} {Y : 𝔽} (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S (y ω)) (hy : Tendsto y 𝓤 (𝓝 Y)) : ⟪Y, e₀⟫ = 0 ∧ Y ≠ 0 := by
  have h1 := h.mark_depth hS hS' hr.le hM
  obtain ⟨h2, -, C, h4⟩ := mark_limit h.small h1 (hy.inner h.e) (hy.inner h.d)
  have h5 := h.norm_limit hy (h1.and h4 |>.mono fun ω hω => ⟨hω.1.nonneg, hω.2⟩)
  refine ⟨h2, ?_⟩
  rintro rfl
  rw [norm_zero, zero_pow two_ne_zero] at h5
  exact (pow_pos hr 2).ne h5

variable (h : FourSettles 𝓕 D V w₀ e₀ d₀) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 < r) (hG : G.Finite)
include h hS hS' hr hG

/-- **Short words separate the points near a mark.** -/
theorem FourSettles.words (hV : FourGeneral V e₀ G') (hG' : ∀ g ∈ G, ∀ g' ∈ G, ∀ k : Fin 4, (g'⁻¹ * g) ^ (k : ℕ) ∈ G') :
    ∀ᶠ ω in 𝓕, ∀ y, (D ω).Marked S y → ∀ g ∈ G, ∀ g' ∈ G,
      FreeGroup.lift (D ω).move g y = FreeGroup.lift (D ω).move g' y → g = g' := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝓥 h𝓥 => ?_
  by_contra hcon
  have hU := h.mono h𝓥
  have hbad : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : 𝔽 × G × G, (D ω).Marked S p.1 ∧
      FreeGroup.lift (D ω).move p.2.1 p.1 = FreeGroup.lift (D ω).move p.2.2 p.1 ∧ p.2.1 ≠ p.2.2 := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hcon] with ω hω
    by_contra hB
    refine hω fun y h1 g hg g' hg' h2 => ?_
    by_contra h3
    exact hB ⟨(y, ⟨g, hg⟩, ⟨g', hg'⟩), h1, h2, fun h4 => h3 (congrArg Subtype.val h4)⟩
  obtain ⟨p, hp⟩ := hbad.choice
  haveI := hG.to_subtype
  obtain ⟨g, hg⟩ := 𝓥.exists_const fun ω => (p ω).2.1
  obtain ⟨g', hg'⟩ := 𝓥.exists_const fun ω => (p ω).2.2
  obtain ⟨Y, hY⟩ := exists_limit4 (r := r) 𝓥 (y := fun ω => (p ω).1) (hp.mono fun ω hω => hS _ hω.1.1)
  obtain ⟨h1, h2⟩ := hU.mark hS hS' hr (hp.mono fun ω hω => hω.1) hY
  have h3 : FreeGroup.lift V g Y = FreeGroup.lift V g' Y := by
    refine tendsto_nhds_unique (Settle.lift hU.letter g hY) ((Settle.lift hU.letter g' hY).congr' ?_)
    filter_upwards [hp, hg, hg'] with ω h4 h5 h6
    have h7 := h4.2.1
    rw [h5, h6] at h7
    exact h7.symm
  set u := (g'.1)⁻¹ * g.1 with hu
  have hne : u ≠ 1 := by
    obtain ⟨ω, h4, h5, h6⟩ := (hp.and (hg.and hg')).exists
    intro h7
    refine h4.2.2 ?_
    rw [h5, h6]
    exact Subtype.ext (inv_mul_eq_one.1 h7).symm
  -- the word fixes the limit
  have h4 : FreeGroup.lift V u Y = Y := by
    rw [hu, _root_.map_mul, _root_.map_inv]
    change (FreeGroup.lift V g'.1).symm (FreeGroup.lift V g.1 Y) = Y
    rw [h3, LinearIsometryEquiv.symm_apply_apply]
  have h5 : ∀ k : ℕ, FreeGroup.lift V (u ^ k) Y = Y := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, _root_.map_one]
      rfl
    | succ k ih =>
      rw [pow_succ, _root_.map_mul]
      change FreeGroup.lift V (u ^ k) (FreeGroup.lift V u Y) = Y
      rw [h4, ih]
  have h6 : Function.Injective fun k : Fin 4 => u ^ (k : ℕ) := fun k k' h7 =>
    Fin.ext (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree hne) h7)
  exact h2 (hV _ h6 (fun k => hG' g.1 g.2 g'.1 g'.2 k) Y fun k => by
    change ⟪FreeGroup.lift V (u ^ (k : ℕ)) Y, e₀⟫ = 0
    rw [h5]
    exact h1)

/-- **At most three marks** can be reached from a mark by short words. -/
theorem FourSettles.marks (hV : FourGeneral V e₀ G) : ∀ᶠ ω in 𝓕, ∀ y, (D ω).Marked S y → ∀ w : Fin 4 → FreeGroup (FourLetter a),
    (∀ i, w i ∈ G ∧ (D ω).Marked S (FreeGroup.lift (D ω).move (w i) y)) → ¬Function.Injective w := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝓥 h𝓥 => ?_
  by_contra hcon
  have hU := h.mono h𝓥
  have hbad : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : 𝔽 × (Fin 4 → G), (D ω).Marked S p.1 ∧
      (∀ i, (D ω).Marked S (FreeGroup.lift (D ω).move (p.2 i) p.1)) ∧ Function.Injective p.2 := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hcon] with ω hω
    by_contra hB
    refine hω fun y h1 w hw hinj => hB ⟨(y, fun i => ⟨w i, (hw i).1⟩), h1, fun i => (hw i).2, fun i j hij => hinj ?_⟩
    exact congrArg Subtype.val hij
  obtain ⟨p, hp⟩ := hbad.choice
  haveI := hG.to_subtype
  obtain ⟨w, hw⟩ := 𝓥.exists_const fun ω => (p ω).2
  obtain ⟨Y, hY⟩ := exists_limit4 (r := r) 𝓥 (y := fun ω => (p ω).1) (hp.mono fun ω hω => hS _ hω.1.1)
  obtain ⟨-, h2⟩ := hU.mark hS hS' hr (hp.mono fun ω hω => hω.1) hY
  obtain ⟨ω₀, h3, h4⟩ := (hp.and hw).exists
  have hinj : Function.Injective fun i => (w i).1 := fun i j hij => by
    have h5 := h3.2.2
    rw [h4] at h5
    exact h5 (Subtype.ext hij)
  refine h2 (hV _ hinj (fun i => (w i).2) Y fun i => ?_)
  refine (hU.mark hS hS' hr (y := fun ω => FreeGroup.lift (D ω).move (w i) (p ω).1) ?_ (Settle.lift hU.letter (w i).1 hY)).1
  filter_upwards [hp, hw] with ω h5 h6
  have h7 := h5.2.1 i
  rwa [h6] at h7

end Paper4
