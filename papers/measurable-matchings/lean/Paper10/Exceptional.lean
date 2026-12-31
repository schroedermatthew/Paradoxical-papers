import Paper10.FormulaTwentyFive

/-!
# Paper 10: good members and exceptional points (proof of Proposition 10, comparison of two sets)

Let `M` be a matching of `G` and let `B` be a Borel set. A member `K` of `critComps G L B` is good if `M` covers all its points and
exactly one edge of `M` leaves it. The exceptional points for `B` are the points outside `B` that lie in no good member and the points of
`B` that are not the end of the edge that leaves some good member.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {B K : Set X} {L : ℕ} {M : X → X} {x y : X}

/-- The good members of `critComps G L B` for the matching `M`. -/
structure IsGood (G : SimpleGraph X) (L : ℕ) (B : Set X) (M : X → X) (K : Set X) : Prop where
  mem : K ∈ critComps G L B
  covered : ∀ x ∈ K, M x ≠ x
  exit : ∃! x, x ∈ K ∧ M x ∉ K

/-- The union of the good members. -/
def goodPart (G : SimpleGraph X) (L : ℕ) (B : Set X) (M : X → X) : Set X := ⋃₀ {K | IsGood G L B M K}

/-- The exceptional points for `B`. -/
def exceptional (G : SimpleGraph X) (L : ℕ) (B : Set X) (M : X → X) : Set X :=
  {x | x ∉ B ∧ x ∉ goodPart G L B M} ∪ {x | x ∈ B ∧ M x ∉ goodPart G L B M}

/-- An edge of the matching that leaves a member of `critComps G L B` ends in `B`. -/
theorem exit_mem (hM : IsMatching G M) (hK : K ∈ critComps G L B) (hx : x ∈ K) (h : M x ∉ K) : M x ∈ B := by
  by_contra h1
  exact h (oddComps_closed hK.1.1 x hx _ (hM.adj x fun h2 => h (h2.symm ▸ hx)) h1)

/-- The number of edges of the matching that leave a covered member is odd. -/
theorem odd_exits (hM : IsMatching G M) (hKf : K.Finite) (hodd : Odd K.ncard) (hc : ∀ x ∈ K, M x ≠ x) : Odd {x | x ∈ K ∧ M x ∉ K}.ncard := by
  have h1 : Even {x | x ∈ K ∧ M x ∈ K}.ncard := by
    exact even_ncard_of_invol (m := M) (hKf.subset fun x hx => hx.1) (fun x hx => ⟨hx.2, by rw [hM.invol]; exact hx.1⟩)
      (fun x hx => hc x hx.1) hM.invol
  have h2 : {x | x ∈ K ∧ M x ∈ K}.ncard + {x | x ∈ K ∧ M x ∉ K}.ncard = K.ncard := by
    rw [← ncard_union_eq (s := {x | x ∈ K ∧ M x ∈ K}) (t := {x | x ∈ K ∧ M x ∉ K}) (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
      (hKf.subset fun x hx => hx.1) (hKf.subset fun x hx => hx.1)]
    congr 1
    ext x
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h; by_cases h' : M x ∈ K
      exacts [.inl ⟨h, h'⟩, .inr ⟨h, h'⟩]
  rw [Nat.even_iff] at h1
  rw [Nat.odd_iff] at hodd ⊢
  omega

section Measurable

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {φ : X → ℝ}

theorem goodPart_eq (h : R.IsFam (critComps G L B)) : goodPart G L B M = {x | x ∈ ⋃₀ critComps G L B ∧
    ({y | (∃ K ∈ critComps G L B, x ∈ K ∧ y ∈ K) ∧ y ∈ {y | M y = y}}.encard : ℝ≥0∞) = 0 ∧
    ({y | (∃ K ∈ critComps G L B, x ∈ K ∧ y ∈ K) ∧ y ∈ {y | y ∈ ⋃₀ critComps G L B ∧ ¬∃ K ∈ critComps G L B, y ∈ K ∧ M y ∈ K}}.encard :
      ℝ≥0∞) = 1} := by
  have h1 : ∀ K ∈ critComps G L B, K ∩ {y | y ∈ ⋃₀ critComps G L B ∧ ¬∃ K ∈ critComps G L B, y ∈ K ∧ M y ∈ K} = {x | x ∈ K ∧ M x ∉ K} := by
    intro K hK
    ext y
    constructor
    · rintro ⟨hy, -, h2⟩; exact ⟨hy, fun h3 => h2 ⟨K, hK, hy, h3⟩⟩
    · rintro ⟨hy, h2⟩; exact ⟨hy, ⟨K, hK, hy⟩, fun ⟨N, hN, hy', h3⟩ => h2 (h.eq_of_mem hK hN hy hy' ▸ h3)⟩
  have h2 : ∀ K ∈ critComps G L B, ∀ x ∈ K, (IsGood G L B M K ↔
      ({y | (∃ K ∈ critComps G L B, x ∈ K ∧ y ∈ K) ∧ y ∈ {y | M y = y}}.encard : ℝ≥0∞) = 0 ∧
      ({y | (∃ K ∈ critComps G L B, x ∈ K ∧ y ∈ K) ∧ y ∈ {y | y ∈ ⋃₀ critComps G L B ∧ ¬∃ K ∈ critComps G L B, y ∈ K ∧ M y ∈ K}}.encard :
        ℝ≥0∞) = 1) := by
    intro K hK x hx
    rw [h.inter_eq hK hx, h.inter_eq hK hx, h1 K hK, ENat.toENNReal_eq_zero, encard_eq_zero, ENat.toENNReal_eq_one, encard_eq_one]
    constructor
    · rintro ⟨-, h3, y, hy, h4⟩
      exact ⟨eq_empty_of_forall_notMem fun z hz => h3 z hz.1 hz.2, y, eq_singleton_iff_unique_mem.2 ⟨hy, h4⟩⟩
    · rintro ⟨h3, y, hy⟩
      obtain ⟨h4, h5⟩ := eq_singleton_iff_unique_mem.1 hy
      exact ⟨hK, fun z hz h6 => (h3 ▸ (⟨hz, h6⟩ : z ∈ K ∩ {y | M y = y}) : z ∈ (∅ : Set X)), y, h4, h5⟩
  ext x
  constructor
  · rintro ⟨K, hK, hx⟩; exact ⟨⟨K, hK.mem, hx⟩, (h2 K hK.mem x hx).1 hK⟩
  · rintro ⟨⟨K, hK, hx⟩, h3⟩; exact ⟨K, (h2 K hK x hx).2 h3, hx⟩

theorem measurableSet_exits (h : R.IsFam (critComps G L B)) (hMm : Measurable M) :
    MeasurableSet {y | y ∈ ⋃₀ critComps G L B ∧ ¬∃ K ∈ critComps G L B, y ∈ K ∧ M y ∈ K} :=
  (h.measurableSet_sUnion.mem.and (h.measurable.comp (measurable_id.prodMk hMm)).not).setOf

theorem measurableSet_goodPart (h : R.IsFam (critComps G L B)) (hMm : Measurable M) : MeasurableSet (goodPart G L B M) := by
  rw [goodPart_eq h]
  have h1 : MeasurableSet {y | M y = y} := (hMm.eq measurable_id).setOf
  exact (h.measurableSet_sUnion.mem.and (((h.measurable_inter h1).eq_const 0).and
    ((h.measurable_inter (measurableSet_exits h hMm)).eq_const 1))).setOf

theorem measurableSet_exceptional (h : R.IsFam (critComps G L B)) (hB : MeasurableSet B) (hMm : Measurable M) :
    MeasurableSet (exceptional G L B M) :=
  (hB.compl.inter (measurableSet_goodPart h hMm).compl).union (hB.inter (hMm (measurableSet_goodPart h hMm)).compl)

variable [IsProbabilityMeasure μ]

/-- **The exceptional points form a small set** if `M` covers almost everything, if there are almost as many members as points of `B`,
and if almost all points outside `B` lie in some member. -/
theorem exceptional_le (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hB : MeasurableSet B) (hM : IsMatching G M)
    (hMm : Measurable M) : μ.real (exceptional G L B M) ≤
      rest μ G L B + (L + 2) * (μ.real B - (count μ (critComps G L B)).toReal + 2 * μ.real {x | M x = x}) := by
  have h := isFam_critComps (L := L) hG hφ hφm hB
  set 𝒦 := critComps G L B with h𝒦
  set V := goodPart G L B M with hV
  have hVm : MeasurableSet V := measurableSet_goodPart h hMm
  have hfix : MeasurableSet {x | M x = x} := (hMm.eq measurable_id).setOf
  set E := {y | y ∈ ⋃₀ 𝒦 ∧ ¬∃ K ∈ 𝒦, y ∈ K ∧ M y ∈ K} with hE
  have hEm : MeasurableSet E := measurableSet_exits h hMm
  have hKE : ∀ K ∈ 𝒦, K ∩ E = {x | x ∈ K ∧ M x ∉ K} := by
    intro K hK
    ext y
    constructor
    · rintro ⟨hy, -, h2⟩; exact ⟨hy, fun h3 => h2 ⟨K, hK, hy, h3⟩⟩
    · rintro ⟨hy, h2⟩; exact ⟨hy, ⟨K, hK, hy⟩, fun ⟨N, hN, hy', h3⟩ => h2 (h.eq_of_mem hK hN hy hy' ▸ h3)⟩
  obtain ⟨T, hTs, hT, hT1⟩ := h.exists_transversal hφ hφm
  have hcount : (count μ 𝒦).toReal = μ.real T := by rw [h.count_eq_measure hT hTs hT1]; rfl
  -- the members that `M` covers, and the other ones
  have hsub : ∀ 𝒥 ⊆ 𝒦, MeasurableSet (⋃₀ 𝒥) → R.IsFam 𝒥 := fun 𝒥 h1 h2 =>
    isFam_of_subset hG hB (fun K hK => oddComps_subset (h1 hK).1.1) h2
  set 𝒰 : Set (Set X) := {K | K ∈ 𝒦 ∧ (K ∩ {x | M x = x}).Nonempty} with h𝒰
  set 𝒞 : Set (Set X) := {K | K ∈ 𝒦 ∧ ∀ x ∈ K, M x ≠ x} with h𝒞
  have hUm : MeasurableSet (⋃₀ 𝒰) := by
    have h1 : ⋃₀ 𝒰 = {x | ∃ y, R.r x y ∧ ((∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ {x | M x = x})} := by
      ext x
      constructor
      · rintro ⟨K, ⟨hK, y, hy, hy'⟩, hx⟩; exact ⟨y, h.rel K hK x hx y hy, ⟨K, hK, hx, hy⟩, hy'⟩
      · rintro ⟨y, -, ⟨K, hK, hx, hy⟩, hy'⟩; exact ⟨K, ⟨hK, y, hy, hy'⟩, hx⟩
    rw [h1]
    exact (R.measurable_exists (Q := fun x y => (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ {x | M x = x}) measurable_id
      (h.measurable.and (hfix.mem.comp measurable_snd))).setOf
  have hCU : ⋃₀ 𝒞 = ⋃₀ 𝒦 \ ⋃₀ 𝒰 := by
    ext x
    constructor
    · rintro ⟨K, ⟨hK, h1⟩, hx⟩
      exact ⟨⟨K, hK, hx⟩, fun ⟨N, ⟨hN, y, hy, hy'⟩, hx'⟩ => h1 y (h.eq_of_mem hN hK hx' hx ▸ hy) hy'⟩
    · rintro ⟨⟨K, hK, hx⟩, h1⟩; exact ⟨K, ⟨hK, fun y hy hy' => h1 ⟨K, ⟨hK, y, hy, hy'⟩, hx⟩⟩, hx⟩
  have hfamU := hsub 𝒰 (fun K hK => hK.1) hUm
  have hfamC := hsub 𝒞 (fun K hK => hK.1) (by rw [hCU]; exact h.measurableSet_sUnion.diff hUm)
  -- few members have an uncovered point
  have h1 : μ.real (T ∩ ⋃₀ 𝒰) ≤ μ.real {x | M x = x} := by
    refine ENNReal.toReal_mono (by finiteness) ?_
    rw [← hfamU.count_eq_measure (T := T ∩ ⋃₀ 𝒰) (hT.inter hUm) inter_subset_right fun K hK => ?_]
    · exact (hfamU.count_le hfix fun K hK => hK.2).trans (measure_mono inter_subset_right)
    · obtain ⟨x, ⟨hxK, hxT⟩, hx⟩ := hT1 K hK.1
      exact ⟨x, ⟨hxK, hxT, K, hK, hxK⟩, fun y hy => hx y ⟨hy.1, hy.2.1⟩⟩
  -- the edges that leave the other members have different ends in `B`
  have h2 : μ (⋃₀ 𝒞 ∩ T) + μ (⋃₀ 𝒞 ∩ (T \ V)) ≤ μ (⋃₀ 𝒞 ∩ E) := by
    refine hfamC.measure_add_le hT (hT.diff hVm) hEm fun K hK => ?_
    have hKf := hfamC.finite K hK
    obtain ⟨x, ⟨hxK, hxT⟩, hx⟩ := hT1 K hK.1
    have h3 : K ∩ T = {x} := eq_singleton_iff_unique_mem.2 ⟨⟨hxK, hxT⟩, hx⟩
    obtain ⟨-, -, -, -, hodd⟩ := hK.1.1.1
    have h4 := odd_exits hM hKf hodd hK.2
    rw [hKE K hK.1, h3, encard_singleton, ← (hKf.subset fun x hx => hx.1 : {x | x ∈ K ∧ M x ∉ K}.Finite).cast_ncard_eq]
    by_cases h5 : IsGood G L B M K
    · have h6 : K ∩ (T \ V) = ∅ := eq_empty_of_forall_notMem fun y hy => hy.2.2 ⟨K, h5, hy.1⟩
      rw [h6, encard_empty, add_zero]
      exact_mod_cast h4.pos
    · have h6 : (K ∩ (T \ V)).encard ≤ 1 := (encard_le_encard (inter_subset_inter_right K sdiff_subset)).trans (by rw [h3, encard_singleton])
      have h7 : {x | x ∈ K ∧ M x ∉ K}.ncard ≠ 1 := fun h7 => by
        obtain ⟨y, hy⟩ := ncard_eq_one.1 h7
        exact h5 ⟨hK.1, hK.2, y, eq_singleton_iff_unique_mem.1 hy⟩
      have h8 : 2 ≤ {x | x ∈ K ∧ M x ∉ K}.ncard := by have := h4.pos; omega
      calc (1 : ℕ∞) + (K ∩ (T \ V)).encard ≤ 1 + 1 := by gcongr
        _ ≤ _ := by exact_mod_cast h8
  have h3 : μ (⋃₀ 𝒞 ∩ E) ≤ μ B := by
    rw [← (R.measurePreserving_of_invol hMm (hM.rel hG) hM.invol).measure_preimage hB.nullMeasurableSet]
    refine measure_mono ?_
    rintro x ⟨⟨K, hK, hx⟩, hxE⟩
    exact exit_mem hM hK.1 hx fun h4 => hxE.2 ⟨K, hK.1, hx, h4⟩
  set m := μ.real {x | M x = x} with hm
  -- few representatives lie in members that are not good
  have h4 : μ.real (T \ V) ≤ μ.real B - μ.real T + 2 * m := by
    have h5 : μ.real (⋃₀ 𝒞 ∩ T) + μ.real (⋃₀ 𝒞 ∩ (T \ V)) ≤ μ.real B := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_add (by finiteness) (by finiteness)]
      exact ENNReal.toReal_mono (by finiteness) (h2.trans h3)
    have h6 : ∀ x ∈ T, x ∈ ⋃₀ 𝒞 ∨ x ∈ ⋃₀ 𝒰 := fun x hx => by
      by_cases h7 : x ∈ ⋃₀ 𝒰
      · exact .inr h7
      · exact .inl (by rw [hCU]; exact ⟨hTs hx, h7⟩)
    have h7 : μ.real T ≤ μ.real (⋃₀ 𝒞 ∩ T) + μ.real (T ∩ ⋃₀ 𝒰) :=
      (measureReal_mono (s₂ := ⋃₀ 𝒞 ∩ T ∪ T ∩ ⋃₀ 𝒰) fun x hx => (h6 x hx).elim (fun h => .inl ⟨h, hx⟩) fun h => .inr ⟨hx, h⟩).trans
        (measureReal_union_le _ _)
    have h8 : μ.real (T \ V) ≤ μ.real (⋃₀ 𝒞 ∩ (T \ V)) + μ.real (T ∩ ⋃₀ 𝒰) :=
      (measureReal_mono (s₁ := T \ V) (s₂ := ⋃₀ 𝒞 ∩ (T \ V) ∪ T ∩ ⋃₀ 𝒰) fun x hx =>
        (h6 x hx.1).elim (fun h => .inl ⟨h, hx⟩) fun h => .inr ⟨hx.1, h⟩).trans (measureReal_union_le _ _)
    linarith
  -- the members that are not good
  set 𝒩 : Set (Set X) := {K | K ∈ 𝒦 ∧ ¬IsGood G L B M K} with h𝒩
  have hNV : ⋃₀ 𝒩 = ⋃₀ 𝒦 \ V := by
    ext x
    constructor
    · rintro ⟨K, ⟨hK, h1⟩, hx⟩; exact ⟨⟨K, hK, hx⟩, fun ⟨N, hN, hx'⟩ => h1 (h.eq_of_mem hK hN.mem hx hx' ▸ hN)⟩
    · rintro ⟨⟨K, hK, hx⟩, h1⟩; exact ⟨K, ⟨hK, fun h2 => h1 ⟨K, h2, hx⟩⟩, hx⟩
  have hfamN := hsub 𝒩 (fun K hK => hK.1) (by rw [hNV]; exact h.measurableSet_sUnion.diff hVm)
  have h5 : μ.real (⋃₀ 𝒦 \ V) ≤ L * μ.real (T \ V) := by
    have h6 := hfamN.measure_sUnion_le hT (L := L) (fun K hK => hK.1.1.2) fun K hK => by
      obtain ⟨x, hx, -⟩ := hT1 K hK.1; exact ⟨x, hx⟩
    have h7 : ⋃₀ 𝒩 ∩ T ⊆ T \ V := by rw [hNV]; exact fun x hx => ⟨hx.2, hx.1.2⟩
    have h8 := ENNReal.toReal_mono (by finiteness) (h6.trans (mul_le_mul_right (measure_mono h7) _))
    rw [hNV] at h8
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h8
  -- the points of `B` at the ends of the edges that leave the good members
  have hfamG : R.IsFam {K | IsGood G L B M K} := hsub _ (fun K hK => hK.mem) hVm
  have h6 : μ.real (T ∩ V) = μ.real (E ∩ V) := by
    have h7 := hfamG.count_eq_measure (T := T ∩ V) (hT.inter hVm) inter_subset_right fun K hK => by
      obtain ⟨x, ⟨hxK, hxT⟩, hx⟩ := hT1 K hK.mem
      exact ⟨x, ⟨hxK, hxT, K, hK, hxK⟩, fun y hy => hx y ⟨hy.1, hy.2.1⟩⟩
    have h8 := hfamG.count_eq_measure (T := E ∩ V) (hEm.inter hVm) inter_subset_right fun K hK => by
      obtain ⟨x, ⟨hxK, hxE⟩, hx⟩ := hK.exit
      have h9 := hKE K hK.mem
      refine ⟨x, ⟨hxK, (h9 ▸ (⟨hxK, hxE⟩ : x ∈ {x | x ∈ K ∧ M x ∉ K}) : x ∈ K ∩ E).2, K, hK, hxK⟩, fun y hy => hx y ?_⟩
      exact (h9 ▸ (⟨hy.1, hy.2.1⟩ : y ∈ K ∩ E) : y ∈ {x | x ∈ K ∧ M x ∉ K})
    rw [measureReal_def, measureReal_def, ← h7, ← h8]
  have h7 : μ.real (E ∩ V) ≤ μ.real (B ∩ M ⁻¹' V) := by
    refine ENNReal.toReal_mono (by finiteness) ?_
    rw [← (R.measurePreserving_of_invol hMm (hM.rel hG) hM.invol).measure_preimage (hEm.inter hVm).nullMeasurableSet]
    refine measure_mono ?_
    rintro x ⟨⟨⟨K, hK, hx⟩, hxE⟩, hxV⟩
    refine ⟨?_, hxV⟩
    have h8 := exit_mem hM hK hx fun h9 => hxE ⟨K, hK, hx, h9⟩
    rwa [hM.invol] at h8
  have h8 : μ.real (B \ M ⁻¹' V) = μ.real B - μ.real (B ∩ M ⁻¹' V) := by
    have := measureReal_inter_add_sdiff (μ := μ) (s := B) (hMm hVm)
    linarith
  have h9 : μ.real (T \ V) = μ.real T - μ.real (T ∩ V) := by
    have := measureReal_inter_add_sdiff (μ := μ) (s := T) hVm
    linarith
  have h10 : μ.real (exceptional G L B M) ≤ rest μ G L B + μ.real (⋃₀ 𝒦 \ V) + μ.real (B \ M ⁻¹' V) := by
    rw [rest]
    refine (measureReal_mono (s₂ := (B ∪ ⋃₀ 𝒦)ᶜ ∪ (⋃₀ 𝒦 \ V) ∪ (B \ M ⁻¹' V)) ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    rintro x (⟨hx, hxV⟩ | hx)
    · by_cases hxK : x ∈ ⋃₀ 𝒦
      · exact .inl (.inr ⟨hxK, hxV⟩)
      · exact .inl (.inl fun h => h.elim hx hxK)
    · exact .inr hx
  rw [hcount]
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h11 : (L : ℝ) * μ.real (T \ V) ≤ L * (μ.real B - μ.real T + 2 * m) := by gcongr
  linarith

end Measurable

end Paper10
