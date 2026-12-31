import RandomFinitePartitions.Forest

/-! # §5. Orient every uncut edge toward the representative of its cell -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

open Paper10

variable {a : Source}

def loss (a : Source) (J : Random E a.Ω) (s : Γ) :=
  (a.μ.prod μ).real {z | z.1 ∈ J.cut z.2 (s • z.2)}

theorem average_lower (a : Source) (J : Random E a.Ω) :
    2 ≤ ∑ s ∈ S, loss a J s := by
  let π := a.μ.prod μ
  obtain ⟨f,m,r,k⟩ := representative B.listed.some J
  let A (s : Γ) := {z : a.Ω × V | ∃ g : Γ, g • f z = z.2 ∧ (s*g).norm ≤ g.norm}
  have test (s) : MeasurableSet (A s) := (Measurable.exists fun g =>
    (((mp g).measurable.comp m).eq measurable_snd).and measurable_const).setOf
  have dis : (S : Set Γ).PairwiseDisjoint A := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro i hi j hj ⟨z,⟨g,e,h⟩,⟨t,b,c⟩⟩
    obtain rfl := free.inj (e.trans b.symm)
    exact letter_unique hi hj h c
  have small : ∑ s ∈ S, π.real (A s) ≤ 1 := by
    rw [← measureReal_biUnion_finset dis (fun i _ => test i)]
    exact (measureReal_mono (subset_univ _)).trans probReal_univ.le
  have inv (s : Γ) (h : s ∈ S) : s⁻¹ ∈ S := isGenerating_letters.inv_mem s h
  have same : ∑ s ∈ S, π.real (A s⁻¹) = ∑ s ∈ S, π.real (A s) :=
    Finset.sum_bij (fun s _ => s⁻¹) inv (fun _ _ _ _ e => inv_injective e)
      (fun s h => ⟨s⁻¹,inv _ h,inv_inv _⟩) (fun _ _ => rfl)
  have cost (s) (hs : s ∈ S) : 1 ≤ loss a J s + (π.real (A s) + π.real (A s⁻¹)) := by
    let p : a.Ω × V → a.Ω × V := Prod.map id (fun x => s • x)
    have pres : MeasurePreserving p π π := (MeasurePreserving.id _).prod (mp s)
    let L := {z : a.Ω × V | z.1 ∈ J.cut z.2 (s • z.2)}
    have sub : univ ⊆ L ∪ (A s ∪ p ⁻¹' A s⁻¹) := by
      rintro ⟨ω,x⟩ _
      by_cases e : (J.part ω).r x (s • x)
      · right
        have rel : E.r (f (ω,x)) x := E.symm (J.sub _ _ _ (r ω x))
        obtain ⟨g,hg⟩ := related rel
        rcases le_total (s*g).norm g.norm with d|d
        · exact .inl ⟨g,hg,d⟩
        right
        exact ⟨s*g,show (s*g) • f (ω,s • x) = s • x by rw [← k ω _ _ e,mul_smul,hg],
          by rwa [inv_mul_cancel_left]⟩
      exact .inl e
    have z := (measureReal_mono (μ := π) sub).trans
      ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
    rw [probReal_univ,pres.measureReal_preimage (test _).nullMeasurableSet] at z
    exact z
  have h := Finset.sum_le_sum cost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,same,Finset.sum_const,four] at h
  norm_num at h
  linarith

theorem loss_formula (a : Source) (J : Random E a.Ω) (s : Γ) :
    loss a J s = ∫ x, J.sep a.μ x (s • x) ∂μ := by
  let U := {z : a.Ω × V | z.1 ∈ J.cut z.2 (s • z.2)}
  have test : MeasurableSet U := (J.test.comp (measurable_fst.prodMk
    (measurable_snd.prodMk ((mp s).measurable.comp measurable_snd)))).not.setOf
  change (a.μ.prod μ).real U = _
  rw [← integral_indicator_one test]
  refine (integral_prod_symm (U.indicator (1 : a.Ω × V → ℝ))
    ((integrable_const (1:ℝ)).indicator test)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x => integral_indicator_one
    (J.cut_measurable x (s • x)))

theorem lower (D : ℕ) : 1/2 ≤ Fixed.opt (Fixed.GlobalParts B 1 D) := by
  refine le_csInf ⟨_,Fixed.singletons B 1 D⟩ ?_
  rintro t ⟨_,a,J,_,b⟩
  have e (s) (h : s ∈ S) : loss a J s ≤ t := by
    rw [loss_formula]
    apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
      (integrable_const t) (Eventually.of_forall (fun x => b _ _
        (graph.balls.edge x (s • x) (edge.mpr ⟨s,h,rfl⟩)))))
    simp
  have q := (average_lower a J).trans (Finset.sum_le_sum e)
  rw [Finset.sum_const,four,nsmul_eq_mul] at q
  norm_num at q
  linarith

end RandomFinitePartitions.Example
