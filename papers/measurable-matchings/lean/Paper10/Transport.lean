import Paper10.Relation
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Paper 10: consequences of mass transport (Section 2)

Null sets, counting with a relation, maps that move points inside their classes, and families of finite sets.

`count μ 𝒦` is the number `|𝒦|_μ` of the members of a Borel set `𝒦` of pairwise disjoint finite sets. It is defined by the formula
in Section 2, and `count_eq_measure` says that it is the measure of every Borel set with exactly one point in each member.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace MPRel

variable (R : MPRel μ) {α : Type*} [MeasurableSpace α]

/-- The saturation of a null set is null: what holds almost everywhere holds almost everywhere on the whole class. -/
theorem ae_class {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, ∀ y, R.r x y → P y := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h4 : ∀ n, μ ((R.map n).source ∩ R.map n ⁻¹' N) = 0 := fun n => by
    rw [← (R.iso n).measure_image _ inter_subset_left ((R.iso n).preimage N h2)]
    exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) h3
  have h5 : ∀ᵐ x ∂μ, ∀ n, x ∉ (R.map n).source ∩ R.map n ⁻¹' N := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (h4 n)
  filter_upwards [h5] with x hx y hy
  obtain ⟨n, hn, rfl⟩ := R.iff.1 hy
  by_contra hP
  exact hx n ⟨hn, h1 hP⟩

variable [MeasurableEq X]

/-- The number of related points with a measurable property is a measurable function. -/
theorem measurable_encard {g : α → X} (hg : Measurable g) {S : α → X → Prop} (hS : Measurable fun q : α × X => S q.1 q.2)
    (hr : ∀ a y, S a y → R.r (g a) y) : Measurable fun a => ({y | S a y}.encard : ℝ≥0∞) := by
  classical
  have h : (fun a => ({y | S a y}.encard : ℝ≥0∞)) = fun a => ∑' y, if S a y then 1 else 0 := by
    funext a
    rw [← ENNReal.tsum_set_one, tsum_subtype {y | S a y} fun _ => (1 : ℝ≥0∞)]
    rfl
  rw [h]
  exact R.measurable_tsum hg (Measurable.ite hS.setOf measurable_const measurable_const)
    fun a y hy => ite_eq_right fun h => hy (hr a y h)

/-- Counting with a relation: if every point of `A` is related to at least `a` points of `B`, and every point of `B` to at most `b`
points of `A`, then `a μ(A) ≤ b μ(B)`. -/
theorem mul_measure_le {S : X → X → Prop} (hS : Measurable fun q : X × X => S q.1 q.2) (hr : ∀ x y, S x y → R.r x y) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {a b : ℝ≥0∞} (h1 : ∀ x ∈ A, a ≤ ({y | S x y ∧ y ∈ B}.encard : ℝ≥0∞))
    (h2 : ∀ y ∈ B, ({x | S x y ∧ x ∈ A}.encard : ℝ≥0∞) ≤ b) : a * μ A ≤ b * μ B := by
  classical
  let f : X → X → ℝ≥0∞ := fun x y => if S x y ∧ x ∈ A ∧ y ∈ B then 1 else 0
  have hf : Measurable fun q : X × X => f q.1 q.2 := Measurable.ite
    (hS.and ((hA.mem.comp measurable_fst).and (hB.mem.comp measurable_snd))).setOf measurable_const measurable_const
  have h0 : ∀ x y, ¬R.r x y → f x y = 0 := fun x y h => ite_eq_right fun h' => h (hr x y h'.1)
  have h3 : ∀ x ∈ A, a ≤ ∑' y, f x y := fun x hx => by
    refine (h1 x hx).trans (le_of_eq ?_)
    rw [← ENNReal.tsum_set_one, tsum_subtype {y | S x y ∧ y ∈ B} fun _ => (1 : ℝ≥0∞)]
    refine tsum_congr fun y => ?_
    simp only [f, indicator_apply, mem_ofPred_eq, hx, true_and]
  have h4 : ∀ y, ∑' x, f x y ≤ B.indicator (fun _ => b) y := fun y => by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      refine le_trans (le_of_eq ?_) (h2 y hy)
      rw [← ENNReal.tsum_set_one, tsum_subtype {x | S x y ∧ x ∈ A} fun _ => (1 : ℝ≥0∞)]
      refine tsum_congr fun x => ?_
      simp only [f, indicator_apply, mem_ofPred_eq, hy, and_true]
    · rw [indicator_of_notMem hy, nonpos_iff_eq_zero, tsum_eq_zero_iff]
      exact fun x => ite_eq_right fun h => hy h.2.2
  calc a * μ A = ∫⁻ _ in A, a ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in A, ∑' y, f x y ∂μ := setLIntegral_mono' hA h3
    _ ≤ ∫⁻ x, ∑' y, f x y ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∑' x, f x y ∂μ := R.lemma1 f hf h0
    _ ≤ ∫⁻ y, B.indicator (fun _ => b) y ∂μ := lintegral_mono h4
    _ = b * μ B := by rw [lintegral_indicator hB, setLIntegral_const]

/-- If the points of `A` choose different related points of `B`, then `μ(A) ≤ μ(B)`. -/
theorem measure_le_of_injOn {S : X → X → Prop} (hS : Measurable fun q : X × X => S q.1 q.2) (hr : ∀ x y, S x y → R.r x y)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (h1 : ∀ x ∈ A, ∃ y ∈ B, S x y)
    (h2 : ∀ y ∈ B, ∀ x ∈ A, ∀ x' ∈ A, S x y → S x' y → x = x') : μ A ≤ μ B := by
  have h := R.mul_measure_le hS hr hA hB (a := 1) (b := 1) (fun x hx => ?_) (fun y hy => ?_)
  · simpa using h
  · obtain ⟨y, h3, h4⟩ := h1 x hx
    have : 1 ≤ {y | S x y ∧ y ∈ B}.encard := one_le_encard_iff_nonempty.2 ⟨y, h4, h3⟩
    exact_mod_cast ENat.toENNReal_le.2 this
  · have : {x | S x y ∧ x ∈ A}.encard ≤ 1 := encard_le_one_iff.2 fun x x' h h' => h2 y hy x h.2 x' h'.2 h.1 h'.1
    exact_mod_cast ENat.toENNReal_le.2 this

/-- An injective map that moves points inside their classes preserves the measure of a set. -/
theorem measure_image {f : X → X} (hf : Measurable f) (hr : ∀ x, R.r x (f x)) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hfA : InjOn f A) (hAB : f '' A = B) : μ A = μ B := by
  subst hAB
  have hS : Measurable fun q : X × X => f q.1 = q.2 := (hf.comp measurable_fst).eq measurable_snd
  refine le_antisymm (R.measure_le_of_injOn (S := fun x y => f x = y) hS (fun x y h => h ▸ hr x) hA hB (fun x hx => ⟨f x, mem_image_of_mem f hx, rfl⟩)
    fun y _ x hx x' hx' h h' => hfA hx hx' (h.trans h'.symm)) ?_
  refine R.measure_le_of_injOn (S := fun y x => f x = y) (hS.comp measurable_swap)
    (fun x y (h : f y = x) => by rw [← h]; exact R.equiv.symm (hr y)) hB hA ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro x _ y _ y' _ h h'; exact h.symm.trans h'

/-- An involution that moves points inside their classes preserves the measure. -/
theorem measurePreserving_of_invol {f : X → X} (hf : Measurable f) (hr : ∀ x, R.r x (f x)) (h : ∀ x, f (f x) = x) :
    MeasurePreserving f μ μ := by
  refine ⟨hf, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hf hB]
  refine R.measure_image hf hr (hf hB) hB (fun x _ y _ e => by rw [← h x, e, h]) ?_
  ext y
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hy => ⟨f y, by rwa [mem_preimage, h], h y⟩⟩

/-- `𝒦` is a Borel set of pairwise disjoint nonempty finite sets, each of them contained in one class. -/
structure IsFam (𝒦 : Set (Set X)) : Prop where
  finite : ∀ K ∈ 𝒦, K.Finite
  nonempty : ∀ K ∈ 𝒦, K.Nonempty
  disjoint : 𝒦.PairwiseDisjoint id
  rel : ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ K, R.r x y
  measurable : Measurable fun q : X × X => ∃ K ∈ 𝒦, q.1 ∈ K ∧ q.2 ∈ K

end MPRel

/-- The number `|𝒦|_μ` of the members of a family of pairwise disjoint finite sets: every point `x` of a member `K` contributes
`1 / |K|`. -/
noncomputable def count (μ : Measure X) (𝒦 : Set (Set X)) : ℝ≥0∞ :=
  ∫⁻ x, ∑' K : 𝒦, (K : Set X).indicator (fun _ => ((K : Set X).encard : ℝ≥0∞)⁻¹) x ∂μ

namespace MPRel.IsFam

variable {R : MPRel μ} {𝒦 : Set (Set X)}

theorem eq_of_mem [MeasurableEq X] (h : R.IsFam 𝒦) {K L : Set X} (hK : K ∈ 𝒦) (hL : L ∈ 𝒦) {x : X} (hxK : x ∈ K) (hxL : x ∈ L) : K = L := by
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint hK hL hne) hxK hxL

variable [MeasurableEq X] (h : R.IsFam 𝒦)
include h

/-- The member that contains `x`. -/
theorem setOf_eq {K : Set X} (hK : K ∈ 𝒦) {x : X} (hx : x ∈ K) : {y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K} = K := by
  ext y
  exact ⟨fun ⟨L, hL, h1, h2⟩ => h.eq_of_mem hK hL hx h1 ▸ h2, fun hy => ⟨K, hK, hx, hy⟩⟩

/-- The sum in the definition of `count` has at most one term, and it is `1 / |K_x|`. -/
theorem tsum_eq (x : X) : ∑' K : 𝒦, (K : Set X).indicator (fun _ => ((K : Set X).encard : ℝ≥0∞)⁻¹) x =
    (⋃₀ 𝒦).indicator (fun x => ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹) x := by
  by_cases hx : x ∈ ⋃₀ 𝒦
  · obtain ⟨K, hK, hxK⟩ := hx
    rw [indicator_of_mem (mem_sUnion_of_mem hxK hK), h.setOf_eq hK hxK, tsum_eq_single ⟨K, hK⟩, indicator_of_mem hxK]
    exact fun L hL => indicator_of_notMem (fun hxL => hL (Subtype.ext (h.eq_of_mem L.2 hK hxL hxK))) _
  · rw [indicator_of_notMem hx, tsum_eq_zero_iff]
    exact fun K => indicator_of_notMem (fun hxK => hx ⟨K, K.2, hxK⟩) _

theorem measurableSet_sUnion : MeasurableSet (⋃₀ 𝒦) := by
  have h1 : ⋃₀ 𝒦 = {x | ∃ K ∈ 𝒦, x ∈ K ∧ x ∈ K} := by ext x; simp
  rw [h1]
  exact (h.measurable.comp (measurable_id.prodMk measurable_id)).setOf

theorem measurable_size : Measurable fun x => ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞) :=
  R.measurable_encard measurable_id h.measurable fun x y ⟨K, hK, h1, h2⟩ => h.rel K hK x h1 y h2

/-- The formula for `|𝒦|_μ` in Section 2. -/
theorem count_eq : count μ 𝒦 = ∫⁻ x in ⋃₀ 𝒦, ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ ∂μ := by
  rw [count, ← lintegral_indicator h.measurableSet_sUnion]
  exact lintegral_congr h.tsum_eq

/-- Every member sends the mass one, divided equally among its points, to its points in `T`. -/
theorem lintegral_eq (T : Set X) (hT : MeasurableSet T) :
    ∫⁻ x in ⋃₀ 𝒦, ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ * ({y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard : ℝ≥0∞) ∂μ =
      μ (⋃₀ 𝒦 ∩ T) := by
  classical
  let S : X → X → Prop := fun x y => ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K
  have hS : Measurable fun q : X × X => S q.1 q.2 := h.measurable
  have hSr : ∀ x y, S x y → R.r x y := fun x y ⟨K, hK, h1, h2⟩ => h.rel K hK x h1 y h2
  have hsymm : ∀ x y, S x y → S y x := fun x y ⟨K, hK, h1, h2⟩ => ⟨K, hK, h2, h1⟩
  let f : X → X → ℝ≥0∞ := fun x y => if S x y ∧ y ∈ T then ({z | S x z}.encard : ℝ≥0∞)⁻¹ else 0
  have hf : Measurable fun q : X × X => f q.1 q.2 := Measurable.ite (hS.and (hT.mem.comp measurable_snd)).setOf
    ((h.measurable_size.comp measurable_fst).inv) measurable_const
  have h0 : ∀ x y, ¬R.r x y → f x y = 0 := fun x y hxy => ite_eq_right fun h' => hxy (hSr x y h'.1)
  have h1 : ∀ x, ∑' y, f x y = (⋃₀ 𝒦).indicator
      (fun x => ({y | S x y}.encard : ℝ≥0∞)⁻¹ * ({y | S x y ∧ y ∈ T}.encard : ℝ≥0∞)) x := by
    intro x
    have h2 : ∑' y, f x y = ({y | S x y}.encard : ℝ≥0∞)⁻¹ * ({y | S x y ∧ y ∈ T}.encard : ℝ≥0∞) := by
      rw [← ENNReal.tsum_set_one {y | S x y ∧ y ∈ T}, tsum_subtype {y | S x y ∧ y ∈ T} fun _ => (1 : ℝ≥0∞), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      simp only [f, indicator_apply, mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    rw [h2]
    by_cases hx : x ∈ ⋃₀ 𝒦
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h3 : {y | S x y ∧ y ∈ T} = ∅ := eq_empty_of_forall_notMem fun y ⟨⟨K, hK, h4, _⟩, _⟩ => hx ⟨K, hK, h4⟩
      rw [h3]; simp
  have h2 : ∀ y, ∑' x, f x y = (⋃₀ 𝒦 ∩ T).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ ⋃₀ 𝒦 ∩ T
    · rw [indicator_of_mem hy]
      obtain ⟨⟨K, hK, hyK⟩, hyT⟩ := hy
      have h3 : ∀ x, f x y = K.indicator (fun _ => (K.encard : ℝ≥0∞)⁻¹) x := by
        intro x
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          simp only [f, S]
          rw [ite_eq_left ⟨⟨K, hK, hx, hyK⟩, hyT⟩, h.setOf_eq hK hx]
        · rw [indicator_of_notMem hx]
          exact ite_eq_right fun ⟨⟨L, hL, h4, h5⟩, _⟩ => hx (h.eq_of_mem hL hK h5 hyK ▸ h4)
      rw [tsum_congr h3, ← tsum_subtype K fun _ => (K.encard : ℝ≥0∞)⁻¹, ENNReal.tsum_set_const]
      have h4 : (K.encard : ℝ≥0∞) ≠ 0 := by
        rw [Ne, ENat.toENNReal_eq_zero, encard_eq_zero]; exact (h.nonempty K hK).ne_empty
      have h5 : (K.encard : ℝ≥0∞) ≠ ∞ := by
        rw [Ne, ENat.toENNReal_eq_top]; exact (h.finite K hK).encard_lt_top.ne
      exact ENNReal.mul_inv_cancel h4 h5
    · rw [indicator_of_notMem hy, tsum_eq_zero_iff]
      exact fun x => ite_eq_right fun ⟨⟨L, hL, _, h5⟩, h6⟩ => hy ⟨⟨L, hL, h5⟩, h6⟩
  have h3 := R.lemma1 f hf h0
  rw [lintegral_congr h1, lintegral_congr h2, lintegral_indicator h.measurableSet_sUnion,
    lintegral_indicator (h.measurableSet_sUnion.inter hT), setLIntegral_const, one_mul] at h3
  exact h3

/-- A Borel set with at least one point in every member has at least the measure `|𝒦|_μ`. -/
theorem count_le {T : Set X} (hT : MeasurableSet T) (h1 : ∀ K ∈ 𝒦, (K ∩ T).Nonempty) : count μ 𝒦 ≤ μ (⋃₀ 𝒦 ∩ T) := by
  rw [h.count_eq, ← h.lintegral_eq T hT]
  refine setLIntegral_mono' h.measurableSet_sUnion fun x ⟨K, hK, hx⟩ => ?_
  have h2 : (1 : ℝ≥0∞) ≤ ({y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard : ℝ≥0∞) := by
    obtain ⟨y, hy, hyT⟩ := h1 K hK
    have : 1 ≤ {y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard := one_le_encard_iff_nonempty.2 ⟨y, ⟨K, hK, hx, hy⟩, hyT⟩
    exact_mod_cast ENat.toENNReal_le.2 this
  calc _ = ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ _ := by gcongr

/-- The number `|𝒦|_μ` is at most the measure of the union. -/
theorem count_le_sUnion : count μ 𝒦 ≤ μ (⋃₀ 𝒦) := by
  simpa using h.count_le MeasurableSet.univ fun K hK => by simpa using h.nonempty K hK

/-- A Borel set with at most one point in every member has at most the measure `|𝒦|_μ` inside the union. -/
theorem le_count {T : Set X} (hT : MeasurableSet T) (h1 : ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ K, x ∈ T → y ∈ T → x = y) :
    μ (⋃₀ 𝒦 ∩ T) ≤ count μ 𝒦 := by
  rw [h.count_eq, ← h.lintegral_eq T hT]
  refine setLIntegral_mono' h.measurableSet_sUnion fun x ⟨K, hK, hx⟩ => ?_
  have h2 : ({y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard : ℝ≥0∞) ≤ 1 := by
    have : {y | (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard ≤ 1 := encard_le_one_iff.2 fun y z ⟨⟨L, hL, h3, h4⟩, h5⟩ ⟨⟨M, hM, h6, h7⟩, h8⟩ =>
      h1 L hL y h4 z (h.eq_of_mem hL hM h3 h6 ▸ h7) h5 h8
    exact_mod_cast ENat.toENNReal_le.2 this
  calc _ ≤ ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

/-- The number `|𝒦|_μ` is the measure of every Borel set of representatives. -/
theorem count_eq_measure {T : Set X} (hT : MeasurableSet T) (hsub : T ⊆ ⋃₀ 𝒦) (h1 : ∀ K ∈ 𝒦, ∃! x, x ∈ K ∧ x ∈ T) : count μ 𝒦 = μ T := by
  have h2 : ⋃₀ 𝒦 ∩ T = T := inter_eq_right.2 hsub
  refine le_antisymm (h2 ▸ h.count_le hT fun K hK => ?_) (h2 ▸ h.le_count hT fun K hK x hx y hy h3 h4 => ?_)
  · obtain ⟨x, hx, -⟩ := h1 K hK
    exact ⟨x, hx⟩
  · exact (h1 K hK).unique ⟨hx, h3⟩ ⟨hy, h4⟩

end MPRel.IsFam

end Paper10
