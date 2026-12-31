import Paper10.Atomless
import Paper10.Choice

/-!
# Paper 10: comparing numbers of members (Section 8)

Estimates for the number `|𝒦|_μ` of members of a Borel family and for the measure of its union.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {𝒦 𝒥 : Set (Set X)} {φ : X → ℝ}

namespace MPRel.IsFam

variable (h : R.IsFam 𝒦)
include h

theorem inter_eq {K : Set X} (hK : K ∈ 𝒦) {x : X} (hx : x ∈ K) (T : Set X) : {y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ T} = K ∩ T := by
  rw [← h.setOf_eq hK hx]; rfl

theorem measurable_inter {T : Set X} (hT : MeasurableSet T) :
    Measurable fun x => ({y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard : ℝ≥0∞) :=
  R.measurable_encard measurable_id (h.measurable.and (hT.mem.comp measurable_snd)) fun _ _ ⟨⟨K, hK, hx, hy⟩, _⟩ => h.rel K hK _ hx _ hy

/-- If every member contains at least as many points of `E` as of `D` and `D'` together, then the same holds for the measures. -/
theorem measure_add_le {D D' E : Set X} (hD : MeasurableSet D) (hD' : MeasurableSet D') (hE : MeasurableSet E)
    (h1 : ∀ K ∈ 𝒦, (K ∩ D).encard + (K ∩ D').encard ≤ (K ∩ E).encard) :
    μ (⋃₀ 𝒦 ∩ D) + μ (⋃₀ 𝒦 ∩ D') ≤ μ (⋃₀ 𝒦 ∩ E) := by
  have h2 : Measurable fun x => ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ *
      ({y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ D}.encard : ℝ≥0∞) := h.measurable_size.inv.mul (h.measurable_inter hD)
  rw [← h.lintegral_eq D hD, ← h.lintegral_eq D' hD', ← h.lintegral_eq E hE, ← lintegral_add_left h2]
  refine setLIntegral_mono' h.measurableSet_sUnion fun x ⟨K, hK, hx⟩ => ?_
  rw [h.inter_eq hK hx, h.inter_eq hK hx, h.inter_eq hK hx, ← mul_add]
  gcongr
  exact_mod_cast ENat.toENNReal_le.2 (h1 K hK)

/-- If every member has at most `L` points and meets `T`, then the union has at most the measure `L μ(⋃₀ 𝒦 ∩ T)`. -/
theorem measure_sUnion_le {T : Set X} (hT : MeasurableSet T) {L : ℕ} (h1 : ∀ K ∈ 𝒦, K.ncard ≤ L) (h2 : ∀ K ∈ 𝒦, (K ∩ T).Nonempty) :
    μ (⋃₀ 𝒦) ≤ L * μ (⋃₀ 𝒦 ∩ T) := by
  have h3 := R.mul_measure_le (S := fun x y => ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) h.measurable
    (fun x y ⟨K, hK, hx, hy⟩ => h.rel K hK x hx y hy) h.measurableSet_sUnion (h.measurableSet_sUnion.inter hT) (a := 1) (b := L) ?_ ?_
  · rwa [one_mul] at h3
  · rintro x ⟨K, hK, hx⟩
    obtain ⟨y, hyK, hyT⟩ := h2 K hK
    have h4 : (1 : ℕ∞) ≤ {y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ ⋃₀ 𝒦 ∩ T}.encard :=
      one_le_encard_iff_nonempty.2 ⟨y, ⟨K, hK, hx, hyK⟩, ⟨K, hK, hyK⟩, hyT⟩
    exact_mod_cast ENat.toENNReal_le.2 h4
  · rintro y ⟨⟨K, hK, hy⟩, -⟩
    have h4 : {x | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ x ∈ ⋃₀ 𝒦} ⊆ K := by
      rintro x ⟨⟨L, hL, hx, hy'⟩, -⟩; rwa [h.eq_of_mem hK hL hy hy']
    have h5 : {x | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ x ∈ ⋃₀ 𝒦}.encard ≤ (L : ℕ∞) := by
      refine (encard_le_encard h4).trans ?_
      rw [← (h.finite K hK).cast_ncard_eq]; exact_mod_cast h1 K hK
    exact_mod_cast ENat.toENNReal_le.2 h5

/-- If every member has at least `L` points, then `L |𝒦|_μ` is at most the measure of the union. -/
theorem mul_count_le {L : ℕ} (hφ : Injective φ) (hφm : Measurable φ) (h1 : ∀ K ∈ 𝒦, L ≤ K.ncard) : L * count μ 𝒦 ≤ μ (⋃₀ 𝒦) := by
  obtain ⟨T, hTs, hT, hT1⟩ := h.exists_transversal hφ hφm
  rw [h.count_eq_measure hT hTs hT1]
  have h3 := R.mul_measure_le (S := fun x y => ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) h.measurable
    (fun x y ⟨K, hK, hx, hy⟩ => h.rel K hK x hx y hy) hT h.measurableSet_sUnion (a := L) (b := 1) ?_ ?_
  · rwa [one_mul] at h3
  · intro x hx
    obtain ⟨K, hK, hxK⟩ := hTs hx
    have h4 : (L : ℕ∞) ≤ {y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ ⋃₀ 𝒦}.encard := by
      refine le_trans ?_ (encard_le_encard (s := K) fun y hy => ⟨⟨K, hK, hxK, hy⟩, K, hK, hy⟩)
      rw [← (h.finite K hK).cast_ncard_eq]; exact_mod_cast h1 K hK
    exact_mod_cast ENat.toENNReal_le.2 h4
  · rintro y ⟨K, hK, hy⟩
    have h4 : {x | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ x ∈ T}.encard ≤ 1 := by
      refine encard_le_one_iff.2 ?_
      rintro x x' ⟨⟨M, hM, hx, hy'⟩, hxT⟩ ⟨⟨M', hM', hx', hy''⟩, hxT'⟩
      obtain rfl := h.eq_of_mem hK hM hy hy'
      obtain rfl := h.eq_of_mem hK hM' hy hy''
      exact (hT1 K hK).unique ⟨hx, hxT⟩ ⟨hx', hxT'⟩
    exact_mod_cast ENat.toENNReal_le.2 h4

/-- The number of members is additive. -/
theorem count_add (hφ : Injective φ) (hφm : Measurable φ) (h𝒥 : R.IsFam 𝒥) (hsub : 𝒥 ⊆ 𝒦) (h' : R.IsFam (𝒦 \ 𝒥)) :
    count μ 𝒦 = count μ 𝒥 + count μ (𝒦 \ 𝒥) := by
  obtain ⟨T, hTs, hT, hT1⟩ := h.exists_transversal hφ hφm
  have h1 : ∀ x ∈ ⋃₀ (𝒦 \ 𝒥), x ∉ ⋃₀ 𝒥 := by
    rintro x ⟨K, ⟨hK, hKJ⟩, hx⟩ ⟨L, hL, hxL⟩
    exact hKJ (h.eq_of_mem hK (hsub hL) hx hxL ▸ hL)
  rw [h.count_eq_measure hT hTs hT1, h𝒥.count_eq_measure (T := T ∩ ⋃₀ 𝒥) (hT.inter h𝒥.measurableSet_sUnion) inter_subset_right,
    h'.count_eq_measure (T := T \ ⋃₀ 𝒥) (hT.diff h𝒥.measurableSet_sUnion), measure_inter_add_sdiff T h𝒥.measurableSet_sUnion]
  · rintro x ⟨hx, hxJ⟩
    obtain ⟨K, hK, hxK⟩ := hTs hx
    exact ⟨K, ⟨hK, fun hKJ => hxJ ⟨K, hKJ, hxK⟩⟩, hxK⟩
  · rintro K ⟨hK, hKJ⟩
    obtain ⟨x, ⟨hxK, hxT⟩, hx⟩ := hT1 K hK
    exact ⟨x, ⟨hxK, hxT, h1 x ⟨K, ⟨hK, hKJ⟩, hxK⟩⟩, fun y hy => hx y ⟨hy.1, hy.2.1⟩⟩
  · intro K hK
    obtain ⟨x, ⟨hxK, hxT⟩, hx⟩ := hT1 K (hsub hK)
    exact ⟨x, ⟨hxK, hxT, K, hK, hxK⟩, fun y hy => hx y ⟨hy.1, hy.2.1⟩⟩

/-- The members on which some choice is possible form a Borel set. -/
theorem measurableSet_exists_choice (hφ : Injective φ) (hφm : Measurable φ) {Q : Set X → (X → ℕ) → Prop}
    (hloc : ∀ K ∈ 𝒦, ∀ c c' : X → ℕ, (∀ x ∈ K, c x = c' x) → Q K c → Q K c')
    (hm : ∀ c, Measurable c → MeasurableSet {x | ∃ K ∈ 𝒦, x ∈ K ∧ Q K c}) : MeasurableSet {x | ∃ K ∈ 𝒦, x ∈ K ∧ ∃ c, Q K c} := by
  obtain ⟨c, hc, hint⟩ := exists_patterns hφ hφm
  have h1 : {x | ∃ K ∈ 𝒦, x ∈ K ∧ ∃ c, Q K c} = ⋃ n, {x | ∃ K ∈ 𝒦, x ∈ K ∧ Q K (c n)} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨K, hK, hx, g, hg⟩
      obtain ⟨n, hn⟩ := hint K (h.finite K hK) g
      exact ⟨n, K, hK, hx, hloc K hK g (c n) (fun y hy => (hn y hy).symm) hg⟩
    · rintro ⟨n, K, hK, hx, hn⟩; exact ⟨K, hK, hx, c n, hn⟩
  rw [h1]
  exact MeasurableSet.iUnion fun n => hm (c n) (hc n)

end MPRel.IsFam

end Paper10
