import Paper9.TowerFrame
import Paper9.CutFolner

/-! §7.2. Empirical probabilities on finite sets of group elements.
They count with multiplicity even for actions with stabilizers. -/

open Set MeasureTheory ProbabilityTheory Topology Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Tower
variable {G X : Type} [Group G] [MulAction G X] {F T : Finset G}

def hits (F : Finset G) (x : X) (A : Set X) :=
  (F : Set G) ∩ (fun g : G => g • x) ⁻¹' A

lemma shift_hits (x : X) (A : Set X) (one : 1 ∈ T) {g : G} (hg : g ∈ T) :
    (hits F x ((fun z => g • z) ⁻¹' A)).ncard + F.card ≤
      (hits F x A).ncard + (T*F).card := by
  let B := hits F x ((fun z => g • z) ⁻¹' A)
  have sub : (fun u => g * u) '' B ⊆ hits F x A ∪ (↑((T * F) \ F) : Set G) := by
    rintro _ ⟨u,⟨f,a⟩,rfl⟩
    by_cases h : g*u ∈ F
    · exact Or.inl ⟨h,show (g*u) • x ∈ A by rw [mul_smul]; exact a⟩
    exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_mul.mpr ⟨_,hg,_,f,rfl⟩,h⟩)
  have fk : F ⊆ T*F := fun x hx => Finset.mem_mul.mpr ⟨_,one,_,hx,one_mul _⟩
  have y := (ncard_le_ncard sub ((F.finite_toSet.inter_of_left _).union
    (Finset.finite_toSet _))).trans (ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ (mul_right_injective _),Set.ncard_coe_finset,
    Finset.card_sdiff_of_subset fk] at y
  change B.ncard + F.card ≤ _
  have f := Finset.card_le_card fk
  omega

variable [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace X]

def empirical (h : F.Nonempty) (x : X) : ProbabilityMeasure X :=
  ProbabilityMeasure.map (⟨uniformOn (F : Set G),
    isProbabilityMeasure_uniformOn F.finite_toSet h⟩ : ProbabilityMeasure G)
    (fun g : G => g • x)

lemma empirical_mass (h : F.Nonempty) (x : X) {A : Set X} (a : MeasurableSet A) :
    (empirical h x : Measure X).real A = (hits F x A).ncard / (F.card : ℝ) := by
  rw [measureReal_def]
  change ((uniformOn (F : Set G)).map (fun g : G => g • x) A).toReal = _
  have f := F.finite_toSet
  rw [Measure.map_apply (measurable_of_countable _) a,uniformOn,cond_apply f.measurableSet,
    Measure.count_apply_finite _ f,Measure.count_apply_finite _ (f.inter_of_left _),
    ← ncard_eq_toFinset_card _ f,← ncard_eq_toFinset_card _ (f.inter_of_left _),
    ← ENNReal.div_eq_inv_mul,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    Set.ncard_coe_finset]
  rfl

lemma shift_mass [MetricSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    (h : F.Nonempty) (x : X) {A : Set X} (a : IsClopen A) (one : 1 ∈ T) {g : G}
    (hg : g ∈ T) {e : ℝ} (lt : ((T*F).card : ℝ) < (1 + e) * F.card) :
    (empirical h x : Measure X).real ((fun z => g • z) ⁻¹' A) ≤
      (empirical h x : Measure X).real A + e := by
  rw [empirical_mass _ _ (a.preimage (continuous_const_smul g)).isOpen.measurableSet,
    empirical_mass _ _ a.isOpen.measurableSet]
  have f : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
  have q : ((hits F x ((fun z => g • z) ⁻¹' A)).ncard : ℝ) + F.card ≤
      (hits F x A).ncard + ((T*F).card : ℝ) := by exact_mod_cast shift_hits (F := F) x A one hg
  rw [div_le_iff₀ f,add_mul,div_mul_cancel₀ _ f.ne']
  linarith only [q,lt]

end Paper9.Tower
