import LampSpeed.WalkHarmonic

/-! For a skew-invariant event A, the conditional law after an arbitrary
finite prefix has the same probability as A. Uniqueness of product
measure on cylinders then makes that probability zero or one. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace LampSpeed.Walk

variable {I X : Type} [MeasurableSpace I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure I) [IsProbabilityMeasure ν]
    (T : I → X → X)

private def cons (p : I × (ℕ → I)) : ℕ → I := fun n => Nat.casesOn n p.1 p.2

private lemma cons_preserving :
    MeasurePreserving (cons (I := I)) (ν.prod (iid ν)) (iid ν) := by
  have mc : Measurable (cons (I := I)) := by
    apply measurable_pi_iff.mpr
    intro n
    cases n
    · exact measurable_fst
    · exact measurable_snd.eval
  refine ⟨mc, ?_⟩
  have e : cons ∘ (fun w : ℕ → I => (w 0, tail w)) = id := by
    funext w n
    cases n <;> rfl
  conv_lhs => rw [← (split_preserving ν).map_eq]
  rw [Measure.map_map mc (split_preserving ν).measurable, e, Measure.map_id]

private def Prefix (n : ℕ) (B : Set (ℕ → I)) : Prop :=
  ∀ u v : ℕ → I, (∀ j < n, u j = v j) → (u ∈ B ↔ v ∈ B)

private def Cond (A : Set (X × (ℕ → I))) (c : ℝ≥0∞) (n : ℕ) (x : X) : Prop :=
  ∀ B : Set (ℕ → I), MeasurableSet B → Prefix n B →
    iid ν (B ∩ slice A x) = c * iid ν B

omit [MeasurableSpace I] [MeasurableSpace X] in
private lemma cons_slice {A : Set (X × (ℕ → I))} (h : skew T ⁻¹' A = A) (x : X) (i : I) :
    Prod.mk i ⁻¹' (cons ⁻¹' slice A x) = slice A (T i x) := by
  exact congrArg (fun B => Prod.mk i ⁻¹' (cons ⁻¹' slice B x)) h.symm

private lemma cond_succ {A : Set (X × (ℕ → I))} (hA : MeasurableSet A)
    (h : skew T ⁻¹' A = A) {c : ℝ≥0∞} {n : ℕ} {x : X}
    (hp : ∀ i, Cond ν A c n (T i x)) : Cond ν A c (n+1) x := by
  intro B mB hB
  have mc := cons_preserving ν
  rw [← mc.measure_preimage (mB.inter (slice_measurable hA x)).nullMeasurableSet,
    ← mc.measure_preimage mB.nullMeasurableSet,
    Measure.prod_apply (mc.measurable (mB.inter (slice_measurable hA x))),
    Measure.prod_apply (mc.measurable mB),
    ← lintegral_const_mul _ (measurable_measure_prodMk_left (mc.measurable mB))]
  apply lintegral_congr
  intro i
  rw [preimage_inter, preimage_inter, cons_slice T h]
  refine hp i _ (measurable_prodMk_left (mc.measurable mB)) ?_
  intro u v he
  apply hB
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact he j (Nat.lt_of_succ_lt_succ hj)

omit [IsProbabilityMeasure μ] in
private lemma cond_ae [Countable I]
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {A : Set (X × (ℕ → I))} (hA : MeasurableSet A) (h : skew T ⁻¹' A = A)
    {c : ℝ≥0∞} (hc : ∀ᵐ x ∂μ, iid ν (slice A x) = c) (n : ℕ) :
    ∀ᵐ x ∂μ, Cond ν A c n x := by
  induction n with
  | zero =>
    filter_upwards [hc] with x hx
    intro B _ hb
    rcases B.eq_empty_or_nonempty with e | ⟨w,hw⟩
    · simp [e]
    · have e : B = univ := eq_univ_iff_forall.mpr fun v =>
        (hb w v (fun _ hj => absurd hj (Nat.not_lt_zero _))).mp hw
      simp [e, hx]
  | succ n ih =>
    have hi : ∀ᵐ x ∂μ, ∀ i, Cond ν A c n (T i x) :=
      ae_all_iff.mpr fun i => (hT i).quasiMeasurePreserving.ae ih
    exact hi.mono fun _ hx => cond_succ ν T hA h hx

omit [MeasurableSpace X] in
private lemma zero_one {A : Set (X × (ℕ → I))}
    {c : ℝ≥0∞} {x : X} (hc : iid ν (slice A x) = c)
    (h : ∀ n, Cond ν A c n x) : c = 0 ∨ c = 1 := by
  by_cases hz : c = 0
  · exact Or.inl hz
  have ht : c ≠ ∞ := hc ▸ measure_ne_top _ _
  have he : c⁻¹ • (iid ν).restrict (slice A x) = iid ν := by
    apply Measure.eq_infinitePi
    intro s t hst
    have hb : Prefix (s.sup id + 1) ((s : Set ℕ).pi t) := by
      intro w v e
      rw [Set.mem_pi, Set.mem_pi]
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [e j (Nat.lt_succ_of_le (Finset.le_sup (f := id) (show j ∈ s from hj)))]
    have mB : MeasurableSet ((s : Set ℕ).pi t) := .pi s.countable_toSet hst
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply mB, h _ _ mB hb,
      ← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul, Measure.infinitePi_pi _ hst]
  have e := congrArg (fun m : Measure (ℕ → I) => m (slice A x)) he
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_self, hc,
    ENNReal.inv_mul_cancel hz ht] at e
  exact Or.inr e.symm

/-- Ergodicity of a one-sided random walk extension of a jointly ergodic
family. No single step is required to act ergodically. -/
theorem skew_ergodic [Fintype I] [MeasurableSingletonClass I]
    (hν : ∀ i, ν {i} ≠ 0)
    (hT : ∀ i, MeasurePreserving (T i) μ μ) (herg : JointErgodic μ T) :
    Ergodic (skew T) (law μ ν) := by
  apply Ergodic.of_preimage_eq (skew_preserving μ ν T hT)
  intro A hA h
  obtain ⟨c, hc⟩ := chance_constant μ ν T hν hT herg hA h
  obtain ⟨x,hx,hx'⟩ := (hc.and (ae_all_iff.mpr (cond_ae μ ν T hT hA h hc))).exists
  have he : law μ ν A = c := by
    rw [Measure.prod_apply hA]
    refine (lintegral_congr_ae hc).trans ?_
    simp
  rw [eventuallyEmptyOrUniv_iff]
  rcases zero_one ν hx hx' with hz | ho
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp (he.trans hz))
  · exact Or.inl (ae_iff.mpr ((prob_compl_eq_zero_iff hA).mpr (he.trans ho)))

end LampSpeed.Walk
