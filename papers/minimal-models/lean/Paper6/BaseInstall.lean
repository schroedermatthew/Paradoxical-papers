import Paper6.BaseField

/-! # Separated simultaneous interpolations for the box field, §3.2 -/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Paper5 Paper5.Insert
open scoped Pointwise
variable {Γ I A : Type} [Group Γ] [Fintype I] [Infinite Γ]
  [TopologicalSpace A] [MulAction Γ A] [ContinuousConstSMul Γ A]

theorem install (s : I → Γ) (q : A → Grid Γ I) (hq : Continuous q)
    (eq : ∀ (g : Γ) x, q (g • x) = g • q x)
    {r : ℝ} (hr : 0 < r) {p : Grid Γ I} (hp : Good s r p)
    {V : Set (Grid Γ I)} (hV : V ∈ 𝓝 p) :
    ∃ K : Set Γ, K.Finite ∧ ∀ D : Set A, IsClopen D → Separated D K →
      ∃ f : C(A,Grid Γ I), (∀ (g : Γ) x, f (g • x) = g • f x) ∧
        (∀ x ∈ D, f x ∈ V) ∧ ∀ x, Good s (r/2) (q x) → Good s r (f x) := by
  classical
  have cyl {z : Γ → Box I} {B : Set (Γ → Box I)} (h : B ∈ 𝓝 z) :
      ∃ F : Finset Γ, ∀ y : Γ → Box I, (∀ t ∈ F, y t = z t) → y ∈ B := by
    rw [nhds_pi,Filter.mem_pi'] at h
    obtain ⟨F,U,hU,sub⟩ := h
    refine ⟨F,fun y hy => sub ?_⟩
    intro t ht
    rw [hy t ht]
    exact mem_of_mem_nhds (hU t)
  obtain ⟨F,sub⟩ := cyl (z := p) (B := V) hV
  obtain ⟨b,hb,hp⟩ := hp
  let d := min b (3/4 - r/2/2)
  have hd : 3/4-r/2 < d := lt_min hb (by linarith)
  let ε := (d - (3/4-r/2)) / (Fintype.card I + 1 : ℝ)
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by positivity)
  have hsmall : 3/4-r/2 < d - Fintype.card I * ε := by
    have e : ε * (Fintype.card I + 1 : ℝ) = d - (3/4-r/2) :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  let S := range s ∪ (range s)⁻¹
  have hs : S.Finite := (finite_range s).union (finite_range s).inv
  have sym (g : Γ) (hg : g ∈ S) : g⁻¹ ∈ S := by
    rcases hg with h|h
    · exact .inr (by simpa)
    · exact .inl h
  obtain ⟨u,hu,hI,hF,hedge⟩ := ramp hs sym F.finite_toSet hε
  let P := {t | u t ≠ 0}
  refine ⟨P ∪ P*S,hu.union (hu.mul hs),fun D hD sep => ?_⟩
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  obtain ⟨j,hj,hfix,hj'⟩ := Layer.offsets hs sym hu hD sep
  let m : Γ × Box I → Box I := fun z => mix (u z.1) (hI _) (p z.1) z.2
  let a : C(A,Box I) := ⟨fun x => m (j x,q x 1),
    (continuous_of_discreteTopology (f := m)).comp (hj.prodMk ((Field.at_site 1).comp hq))⟩
  have hmix (x : A) (v : Γ) : Field.code Γ a x v = m (j (v⁻¹ • x),q x v) := by
    change m (j (v⁻¹ • x), q (v⁻¹ • x) 1) = _
    rw [eq]
    change m (_,q x (v⁻¹⁻¹ * 1)) = _
    simp
  refine ⟨Field.code Γ a,Field.code_eq a,fun x hx => sub _ ?_,fun x h => ?_⟩
  · intro t ht
    have h₁ := hF t ht
    change Field.code Γ a x t = p t
    rw [hmix,hfix _ hx _ (by change u t ≠ 0; rw [h₁]; norm_num)]
    have e : m (t,q x t) = p t := by
      simp [m,mix,h₁]
    exact e
  obtain ⟨c,hc,hq'⟩ := h
  refine ⟨_,hsmall,fun v => ?_⟩
  let y := v⁻¹ • x
  have low : d ≤ min (div s p (j y)) (div s (q x) v) :=
    le_min ((min_le_left _ _).trans (hp _)) ((min_le_right _ _).trans (hc.le.trans (hq' _)))
  apply le_trans (sub_le_sub low (le_refl _))
  apply estimate s p (q x) _ v (j y) (hI _) hε.le (hmix x v)
  intro i
  rw [hmix,mul_inv_rev,inv_inv,mul_smul]
  have hsi : s i ∈ S := .inl (mem_range_self _)
  rcases hj' y (s i) hsi with ⟨h₀,h₁⟩|he
  · have hz : u (j y) = 0 := not_not.mp h₀
    have hz' : u (j (s i • y)) = 0 := not_not.mp h₁
    refine ⟨_,hI (j (s i • y)),by change |u (j (s i • y)) - u (j y)| ≤ ε; simpa [hz,hz'] using hε.le,?_⟩
    change m (j (s i • y),_) = _
    simp [m,mix,hz']
  · refine ⟨_,hI (j y * (s i)⁻¹),hedge _ _ (sym _ hsi),?_⟩
    change m (j (s i • y),_) = _
    rw [he]

end Paper6.Base
