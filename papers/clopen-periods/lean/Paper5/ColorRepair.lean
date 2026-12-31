import Paper5.ColorRoute
import Paper5.ColorAugment

/-! # Repair and residual connectivity (Lemma 16) -/

noncomputable section
namespace Paper5.Cayley

open Set Relation
open scoped Classical

variable {Γ : Type*} [Group Γ] {S : Finset Γ} {C k : ℤ}
  {P : Set Γ} {f g : Γ → Γ → ℤ} {T : Finset Γ} {v w : Γ}

/-- The defect stays on the same finite support and its sum on each
component is unchanged. -/
theorem Balanced.route (hbal : Balanced S k P f T) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hv : 0 < defect S k f v) (hw : defect S k f w < 0)
    (hvw : Connected S v w) (hg : Routed S C P f v g w) : Balanced S k P g T := by
  have hv' := hbal.1 v hv.ne'
  have hw' := hbal.1 w hw.ne
  constructor
  · intro x hx
    by_cases hxv : x = v
    · exact hxv.symm ▸ hv'
    by_cases hxw : x = w
    · exact hxw.symm ▸ hw'
    rw [hg.effect hsym k x, ite_eq_right hxv, ite_eq_right hxw, sub_zero, add_zero] at hx
    exact hbal.1 x hx
  · intro a
    have he : Connected S a v ↔ Connected S a w :=
      ⟨fun h => .trans _ _ _ h hvw, fun h => .trans _ _ _ h (.symm _ _ hvw)⟩
    simp_rw [hg.effect hsym k]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hbal.2 a]
    simp [hv'.1, hw'.1, he]

/-- Total positive defect is a natural number. -/
def mass (S T : Finset Γ) (k : ℤ) (f : Γ → Γ → ℤ) :=
  ∑ x ∈ T, (defect S k f x).toNat

theorem mass_decreases (hbal : Balanced S k P f T) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hv : 0 < defect S k f v) (hw : defect S k f w < 0)
    (hg : Routed S C P f v g w) : mass S T k g < mass S T k f := by
  have hne : v ≠ w := fun e => hw.not_ge ((e ▸ hv : 0 < defect S k f w).le)
  apply Finset.sum_lt_sum
  · intro x _
    rw [hg.effect hsym]
    by_cases hxw : x = w
    · subst x
      rw [ite_eq_right hne.symm, ite_eq_left rfl]
      omega
    · rw [ite_eq_right hxw]
      split <;> omega
  · refine ⟨v, (hbal.1 v hv.ne').1, ?_⟩
    rw [hg.effect hsym, ite_eq_right hne, ite_eq_left rfl]
    omega

/-- The existence part of Lemma 16. -/
theorem repair {f : Γ → Γ → ℤ} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    (hcross : Crosses S C P f) (hbal : Balanced S k P f T) :
    ∃ g, Valid S C g ∧ Modifies S P f g ∧ ∀ x, divAt S g x = k := by
  by_cases hpos : ∃ x, 0 < defect S k f x
  · obtain ⟨v, hv⟩ := hpos
    have hnv := (hbal.1 v hv.ne').2
    have hneg : ∃ w, FreePath S C P f v w ∧ defect S k f w < 0 := by
      by_contra! hn
      exact hv.ne' (all_reached hsym hf hg hl hk hcross hbal hnv hn).1
    obtain ⟨w, hpath, hw⟩ := hneg
    obtain ⟨g, hroute⟩ := Routed.of_path hpath
    have hmod := hroute.modifies hsym
    have hbal' := hbal.route hsym hv hw (path_outside hnv hpath).1 hroute
    obtain ⟨q, hq, hq', he⟩ := repair hsym (hroute.valid hf) hg hl hk (hcross.modify hmod) hbal'
    exact ⟨q, hq, hmod.trans hq', he⟩
  · push Not at hpos
    refine ⟨f, hf, Modifies.refl _ _ _, ?_⟩
    intro x
    by_contra hn
    have hneg : defect S k f x < 0 :=
      lt_of_le_of_ne (hpos x) (sub_ne_zero.mpr (Ne.symm hn))
    have hx : x ∈ T.filter (Connected S x) :=
      Finset.mem_filter.mpr ⟨(hbal.1 _ hneg.ne).1, .refl _⟩
    have hs := Finset.sum_lt_sum (s := T.filter (Connected S x))
      (fun y _ => hpos y) ⟨x, hx, hneg⟩
    rw [hbal.2 x, Finset.sum_const_zero] at hs
    exact lt_irrefl _ hs
termination_by mass S T k f
decreasing_by exact mass_decreases hbal hsym hv hw hroute

/-- Every repair has free paths between any two exterior points in the
same original component. -/
theorem repaired_connectivity (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    (hcross : Crosses S C P f) (hvalid : Valid S C g) (hm : Modifies S P f g)
    (hdiv : ∀ x, divAt S g x = k) (hv : v ∉ P) (hw : w ∉ P) (hvw : Connected S v w) :
    FreePath S C P g v w := by
  have he (x : Γ) : defect S k g x = 0 := by rw [defect, hdiv, sub_self]
  have hbal : Balanced S k P g ∅ := ⟨fun x h => (h (he x)).elim, by simp⟩
  exact (all_reached hsym hvalid hg hl hk (hcross.modify hm) hbal hv
    (fun x _ => (he x).ge)).2 w ⟨hvw, hw⟩

/-- Lemma 16, with the two conclusions quantified separately. -/
theorem lemma16 (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    (hcross : Crosses S C P f) (hbal : Balanced S k P f T) :
    (∃ g, Valid S C g ∧ Modifies S P f g ∧ ∀ x, divAt S g x = k) ∧
    ∀ g, Valid S C g → Modifies S P f g → (∀ x, divAt S g x = k) →
      ∀ v ∉ P, ∀ w ∉ P, Connected S v w → FreePath S C P g v w :=
  ⟨repair hsym hf hg hl hk hcross hbal, fun _ hv hm hd _ hx _ hy h =>
    repaired_connectivity hsym hg hl hk hcross hv hm hd hx hy h⟩

end Paper5.Cayley
