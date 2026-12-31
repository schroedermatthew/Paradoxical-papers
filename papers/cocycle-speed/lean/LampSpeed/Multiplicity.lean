import LampSpeed.Transport

/-! Section 4. A fixed finite list of identity moves suffices on a large
event. The fiber count is on group elements, including stabilizers. -/

open LampSpeed.Strip
open MeasureTheory Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace LampSpeed.Transport

variable {G X N : Type} [Group G] [MeasurableSpace X] [MulAction G X]
  [AddCommGroup N] [Module R N] {μ : Measure X} (t : Transport G N μ)

def Test (J : ℕ) (F : Finset G) : Set X :=
  {x | t.label x ≤ J ∧ ∀ g : G, t.C g x = 1 → t.label (g • x) = t.label x → g ∈ F}

lemma test_meas [Countable G] (J : ℕ) (F : Finset G) : MeasurableSet (t.Test J F) := by
  unfold Test
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_le t.ml measurable_const) ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun g => ?_
  by_cases h : g ∈ F
  · simp [h]
  · have he : MeasurableSet {x | t.C g x = 1} :=
      (t.meas g) (measurableSet_singleton _)
    have hl := measurableSet_eq_fun (t.ml.comp (t.pmp g).measurable) t.ml
    convert (he.inter hl).compl using 1
    ext x
    simp [h, imp_iff_not_or]

lemma large_test [Countable G] [IsProbabilityMeasure μ] :
    ∃ J : ℕ, ∃ F : Finset G, μ (t.Test J F)ᶜ < 1/8 := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let F (J : ℕ) := (range J).image f
  let A (J : ℕ) := (t.Test J (F J))ᶜ
  have hA : Antitone A := by
    intro i j hij
    refine Set.compl_subset_compl.mpr fun x hx => ⟨hx.1.trans hij, fun g hg hl => ?_⟩
    exact Finset.image_mono f (range_mono hij) (hx.2 g hg hl)
  have he : μ (⋂ n, A n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [t.finite] with x hx
    have hh : ∀ᶠ n : ℕ in atTop, ∀ g ∈ {g | t.C g x = 1 ∧ t.label (g • x) = t.label x},
        g ∈ F n := by
      refine (eventually_all_finite hx).mpr fun g _ => ?_
      obtain ⟨i,rfl⟩ := hf g
      filter_upwards [eventually_gt_atTop i] with n hn
      exact mem_image_of_mem f (mem_range.mpr hn)
    obtain ⟨n, hn, hnx⟩ := (hh.and (eventually_ge_atTop (t.label x))).exists
    exact fun h => (Set.mem_iInter.mp h n) ⟨hnx, fun g h l => hn g ⟨h,l⟩⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (t.test_meas n (F n)).compl.nullMeasurableSet) hA ⟨0, measure_ne_top _ _⟩
  rw [he] at ht
  obtain ⟨J, h⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1/8))).exists
  exact ⟨J, F J, h⟩

/-- A passing endpoint gives a common basepoint for its entire output fiber. -/
theorem count {I : Type} (B : Finset I) (g : I → G) (x : X) (inj : Function.Injective g)
    {J : ℕ} {F : Finset G} {S : Finset (Wreath N)}
    (good : ∀ i ∈ B, g i • x ∈ t.Test J F) (hs : ∀ i ∈ B, t.C (g i) x ∈ S) :
    B.card ≤ F.card * (S.card * (J+1)) := by
  classical
  let h (i : I) := (t.C (g i) x, t.label (g i • x))
  have he : B.image h ⊆ S ×ˢ range (J+1) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨hs i hi, mem_range.mpr (Nat.lt_succ_of_le (good i hi).1)⟩
  refine le_trans (card_le_mul_card_image (f := h) B F.card ?_) (Nat.mul_le_mul_left _ ?_)
  · rintro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    apply card_le_card_of_injOn (fun i => g i * (g a)⁻¹)
    · intro i hi
      obtain ⟨_, heq⟩ := mem_filter.mp hi
      obtain ⟨hc, hl⟩ := Prod.mk.inj heq
      apply (good a ha).2
      · have hp := t.law (g i * (g a)⁻¹) (g a) x
        rw [inv_mul_cancel_right, hc] at hp
        exact mul_right_cancel (hp.symm.trans (one_mul _).symm)
      · rw [← mul_smul, inv_mul_cancel_right]
        exact hl
    · exact fun _ _ _ _ h => inj (mul_right_cancel h)
  · simpa only [card_product, card_range] using card_le_card he

end LampSpeed.Transport
