import Paper6.BaseInput

/-! # One insertion at the identity in §3.4

We keep the original strict margins in both fields. No modification
of the radius parameter is needed for this step.
-/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Filter Paper5 Paper5.Insert Paper5.AmenableModel
open scoped Pointwise

variable {Γ I : Type} [Group Γ] [Fintype I] {r : ℝ}

omit [Group Γ] in
private theorem cylinder {D : Type} [TopologicalSpace D] (x : Γ → D)
    {V : Set (Γ → D)} (hv : V ∈ 𝓝 x) :
    ∃ F : Finset Γ, ∀ y : Γ → D, (∀ t ∈ F, y t = x t) → y ∈ V := by
  rw [nhds_pi,Filter.mem_pi'] at hv
  obtain ⟨F,U,hU,sub⟩ := hv
  refine ⟨F,fun y hy => sub ?_⟩
  intro t ht
  rw [hy t ht]
  exact mem_of_mem_nhds (hU t)

private theorem symmetric_ramp (F : Finset Γ) (T : Set Γ) (ht : T.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Γ → ℝ, {t | u t ≠ 0}.Finite ∧ (∀ t, u t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ F, u t = 1) ∧ ∀ t, ∀ g ∈ T, |u (t*g⁻¹) - u t| ≤ ε := by
  have hs : (T ∪ T⁻¹).Finite := ht.union ht.inv
  have sym (g : Γ) (hg : g ∈ T ∪ T⁻¹) : g⁻¹ ∈ T ∪ T⁻¹ := by
    rcases hg with h|h
    · exact .inr (by simpa)
    · exact .inl h
  obtain ⟨u,hu,hI,hF,hedge⟩ := ramp hs sym F.finite_toSet hε
  exact ⟨u,hu,hI,hF,fun t g hg => hedge t _ (sym g (.inl hg))⟩

/-- A single box-field insertion costs less than the available margin. -/
theorem patch_grid {s : I → Γ} {x p : Grid Γ I} (hx : Good s r x) (hp : Good s r p)
    {V : Set (Grid Γ I)} (hv : V ∈ 𝓝 p) :
    ∃ y ∈ V, Good s r y ∧ {t | y t ≠ x t}.Finite := by
  obtain ⟨F,sub⟩ := cylinder (show Γ → Box I from p) (V := V) hv
  obtain ⟨b,hb,hp⟩ := hp
  obtain ⟨c,hc,hx⟩ := hx
  let d := min b c
  have hd : 3/4-r/2 < d := lt_min hb hc
  let ε := (d - (3/4-r/2)) / (Fintype.card I + 1 : ℝ)
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by positivity)
  have hsmall : 3/4-r/2 < d - Fintype.card I * ε := by
    have e : ε * (Fintype.card I + 1 : ℝ) = d - (3/4-r/2) :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨u,hu,hI,hF,hedge⟩ := symmetric_ramp F _ (finite_range s) hε
  let y : Grid Γ I := fun t => mix (u t) (hI _) (p t) (x t)
  refine ⟨y,sub _ ?_,⟨_,hsmall,fun t => ?_⟩,hu.subset ?_⟩
  · intro t ht
    simp [y,mix,hF t ht]
  · have low : d ≤ min (div s p t) (div s x t) := min_le_min (hp _) (hx _)
    exact (sub_le_sub low le_rfl).trans (estimate s p x y t t (hI t) hε.le rfl
      (fun i => ⟨_,hI _,hedge t _ (mem_range_self i),rfl⟩))
  · intro t ht h
    apply ht
    simp [y,mix,h]

/-- A single probability insertion uses the strict supremum margin. -/
theorem patch_probability (L : Layer Γ) {x p : Values Γ} (hx : L.Good r x) (hp : L.Good r p)
    {V : Set (Values Γ)} (hv : V ∈ 𝓝 p) :
    ∃ y ∈ V, L.Good r y ∧ {t | y t ≠ x t}.Finite := by
  obtain ⟨F,sub⟩ := cylinder (show Γ → DiscreteValue Γ from p) (V := V) hv
  obtain ⟨hK,b,hb,hp⟩ := hp
  obtain ⟨hk,c,hc,hx⟩ := hx
  let d := max b c
  have hd : d < (1+r)*L.δ := max_lt hb hc
  let ε := ((1+r)*L.δ-d)/4
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨u,hu,hI,hF,hedge⟩ := symmetric_ramp F _ L.tests.finite_toSet hε
  let y : Values Γ := fun t => ⟨blend (u t) (p t).val (x t).val⟩
  refine ⟨y,sub _ ?_,⟨fun t => ?_,d+2*ε,by unfold ε; linarith,fun t g hg => ?_⟩,hu.subset ?_⟩
  · intro t ht
    simp [y,blend,hF t ht]
  · exact L.convex (hK _) (hk _) (hI _).1 (sub_nonneg.mpr (hI _).2) (by ring)
  · exact error_blend (L.prob _ (hK _)) (L.prob _ (hk _)) (hI _)
      (hedge _ _ hg) ((hp _ _ hg).trans (le_max_left _ _)) ((hx _ _ hg).trans (le_max_right _ _))
  · intro t ht h
    apply ht
    simp [y,blend,h]

def Changed (x y : Inputs Γ I) : Prop :=
  {t | y.1.1 t ≠ x.1.1 t}.Finite ∧
  (∀ i, {t | (y.1.2 i).1 t ≠ (x.1.2 i).1 t}.Finite) ∧
  (∀ i, {t | y.2 i t ≠ x.2 i t}.Finite)

/-- Patch a neighborhood in all three kinds of fields. -/
theorem patch {s : I → Γ} {L : Index Γ → Layer Γ} {x p : Inputs Γ I}
    (hx : x ∈ valid s L r) (hp : p ∈ valid s L r)
    {V : Set (Inputs Γ I)} (hv : V ∈ 𝓝 p) :
    ∃ y ∈ V, y ∈ valid s L r ∧ Changed x y := by
  classical
  obtain ⟨B,hb,Q,hq,sub⟩ := Filter.mem_prod_iff.mp
    (show V ∈ 𝓝 p.1 ×ˢ 𝓝 p.2 by rw [← nhds_prod_eq]; exact hv)
  obtain ⟨U,hu,C,hc,sub'⟩ := Filter.mem_prod_iff.mp
    (show B ∈ 𝓝 p.1.1 ×ˢ 𝓝 p.1.2 by rw [← nhds_prod_eq]; exact hb)
  obtain ⟨u,hu',hgood,hu''⟩ := patch_grid hx.1 hp.1 hu
  obtain ⟨c,hc',_,hc''⟩ := ColorSpace.finite_change x.1.2 p.1.2 hc
  rw [nhds_pi,Filter.mem_pi'] at hq
  obtain ⟨J,T,hT,subQ⟩ := hq
  have step (i : Index Γ) : ∃ y : Values Γ, (i ∈ J → y ∈ T i) ∧ (L i).Good r y ∧
      {t | y t ≠ x.2 i t}.Finite := by
    by_cases h : i ∈ J
    · obtain ⟨y,hy,hy'⟩ := patch_probability (L i) (hx.2 i) (hp.2 i) (hT i)
      exact ⟨y,fun _ => hy,hy'⟩
    exact ⟨_,fun e => (h e).elim,hx.2 i,by simp⟩
  choose a ha ga fa using step
  exact ⟨((u,c),a),sub ⟨sub' ⟨hu',hc'⟩,subQ ha⟩,⟨hgood,ga⟩,hu'',hc'',fa⟩

end Paper6.Base
