import Paper10.FamilyCount
import Paper10.Local
import Paper10.Sizes

/-!
# Paper 10: components of bounded size (proof of Proposition 10, second step)

`critComps G L A` is the set `𝒦` of all components of `G - A` that have an odd number of at most `L` vertices and satisfy (24). The
members of `smallComps G L A` need not satisfy (24). `exists_better` replaces `A` by the larger set `B`, and `formula25` is (25).
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*}

/-- The components of `G - A` with an odd number of at most `L` vertices. -/
def smallComps (G : SimpleGraph X) (L : ℕ) (A : Set X) : Set (Set X) := {K | K ∈ oddComps G A ∧ K.ncard ≤ L}

/-- The components of `G - A` that have an odd number of at most `L` vertices and satisfy (24). -/
def critComps (G : SimpleGraph X) (L : ℕ) (A : Set X) : Set (Set X) := {K | K ∈ smallComps G L A ∧ Critical G K}

/-- The function `c` describes a nonempty set `S ⊆ K` with `o_K(S) ≥ |S|`. -/
def Violates (G : SimpleGraph X) (K : Set X) (c : X → ℕ) : Prop :=
  (K ∩ c ⁻¹' {1}).Nonempty ∧ (K ∩ c ⁻¹' {1}).ncard ≤ oddCount G K (K ∩ c ⁻¹' {1})

variable {G : SimpleGraph X} {A B K T : Set X} {L : ℕ} {c : X → ℕ}

theorem not_critical_iff : ¬Critical G K ↔ ∃ c, Violates G K c := by
  classical
  constructor
  · intro h
    simp only [Critical, not_forall, not_le] at h
    obtain ⟨S, hS, h1, h2⟩ := h
    refine ⟨fun x => if x ∈ S then 1 else 0, ?_⟩
    have h3 : K ∩ (fun x => if x ∈ S then 1 else 0) ⁻¹' {1} = S := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨-, hx⟩; by_contra h4; rw [ite_eq_right h4] at hx; exact absurd hx (by norm_num)
      · exact fun hx => ⟨hS hx, ite_eq_left hx⟩
    rw [Violates, h3]
    exact ⟨h1, Nat.lt_succ_iff.1 h2⟩
  · rintro ⟨c, h1, h2⟩ h3
    have := h3 _ inter_subset_left h1
    omega

theorem violates_congr {c c' : X → ℕ} (h : ∀ x ∈ K, c x = c' x) (h1 : Violates G K c) : Violates G K c' := by
  have h2 : K ∩ c ⁻¹' {1} = K ∩ c' ⁻¹' {1} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun hx => by rw [h x hx]
  rw [Violates, ← h2]
  exact h1

theorem oddComps_closed (hK : K ∈ oddComps G A) : ∀ y ∈ K, ∀ z, G.Adj y z → z ∉ A → z ∈ K := by
  intro y hy z e hz
  obtain ⟨h1, h2⟩ := mem_oddComps_iff hK hy
  rw [h2]
  exact (adj_comp h1 mem_comp_self e).resolve_left hz

/-- The odd components of `G - B` inside `K` correspond to the points of a set `T` of representatives in `K`. -/
theorem ncard_representatives (hKB : ∀ y ∈ K, ∀ z, G.Adj y z → z ∉ B → z ∈ K) (hT : T ⊆ ⋃₀ oddComps G B)
    (hT1 : ∀ C ∈ oddComps G B, ∃! x, x ∈ C ∧ x ∈ T) : {C | C ∈ oddComps G B ∧ C ⊆ K}.ncard = (K ∩ T).ncard := by
  symm
  refine ncard_congr (fun x _ => comp G B x) ?_ ?_ ?_
  · rintro x ⟨hxK, hxT⟩
    obtain ⟨C, hC, hxC⟩ := hT hxT
    rw [← (mem_oddComps_iff hC hxC).2]
    refine ⟨hC, ?_⟩
    rw [(mem_oddComps_iff hC hxC).2]
    exact comp_subset_of_closed hxK hKB
  · rintro x y ⟨-, hxT⟩ ⟨-, hyT⟩ h
    obtain ⟨C, hC, hxC⟩ := hT hxT
    have h1 := (mem_oddComps_iff hC hxC).2
    exact (hT1 C hC).unique ⟨hxC, hxT⟩ ⟨by rw [h1, h]; exact mem_comp_self, hyT⟩
  · rintro C ⟨hC, hCK⟩
    obtain ⟨x, ⟨hxC, hxT⟩, -⟩ := hT1 C hC
    exact ⟨x, ⟨hCK hxC, hxT⟩, (mem_oddComps_iff hC hxC).2.symm⟩

section Measurable

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {φ : X → ℝ}

theorem sUnion_smallComps : ⋃₀ smallComps G L A = {x | x ∉ A ∧ (comp G A x).Finite ∧ (Odd (comp G A x).ncard ∧ (comp G A x).ncard ≤ L)} := by
  ext x
  constructor
  · rintro ⟨K, ⟨hK, h1⟩, hx⟩
    obtain ⟨h2, rfl⟩ := mem_oddComps_iff hK hx
    obtain ⟨-, -, -, h3, h4⟩ := hK
    exact ⟨h2, h3, h4, h1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨_, ⟨⟨x, h1, rfl, h2, h3⟩, h4⟩, mem_comp_self⟩

theorem isFam_smallComps (hG : R.IsGraph G) (hA : MeasurableSet A) : R.IsFam (smallComps G L A) :=
  isFam_of_subset hG hA (fun _ hK => oddComps_subset hK.1) (by
    rw [sUnion_smallComps]; exact measurableSet_card hG hA fun n => Odd n ∧ n ≤ L)

/-- For a Borel function `c` the members of `smallComps G L A` on which `c` describes a violation of (24) form a Borel set. -/
theorem measurableSet_violates (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hA : MeasurableSet A) (hc : Measurable c) :
    MeasurableSet {x | ∃ K ∈ smallComps G L A, x ∈ K ∧ Violates G K c} := by
  have h := isFam_smallComps (L := L) hG hA
  have hc1 : MeasurableSet (c ⁻¹' {1}) := hc (measurableSet_singleton 1)
  -- add all chosen points to `A`
  set B := A ∪ ⋃₀ smallComps G L A ∩ c ⁻¹' {1} with hB
  have hBm : MeasurableSet B := hA.union (h.measurableSet_sUnion.inter hc1)
  obtain ⟨T, hTs, hT, hT1⟩ := (isFam_oddComps hG hBm).exists_transversal hφ hφm
  have h1 : ∀ K ∈ smallComps G L A, oddCount G K (K ∩ c ⁻¹' {1}) = (K ∩ T).ncard := by
    intro K hK
    have h2 := oddComps_closed hK.1
    have h3 : B ∩ K = K ∩ c ⁻¹' {1} := by
      ext x
      constructor
      · rintro ⟨hx | hx, hxK⟩
        · exact absurd hx (mem_oddComps_iff hK.1 hxK).1
        · exact ⟨hxK, hx.2⟩
      · exact fun hx => ⟨.inr ⟨⟨K, hK, hx.1⟩, hx.2⟩, hx.1⟩
    rw [oddCount_eq h2 subset_union_left h3]
    exact ncard_representatives (fun y hy z e hz => h2 y hy z e fun h4 => hz (.inl h4)) hTs hT1
  have h2 : {x | ∃ K ∈ smallComps G L A, x ∈ K ∧ Violates G K c} = {x | x ∈ ⋃₀ smallComps G L A ∧
      ¬({y | (∃ K ∈ smallComps G L A, x ∈ K ∧ y ∈ K) ∧ y ∈ c ⁻¹' {1}}.encard : ℝ≥0∞) = 0 ∧
      ({y | (∃ K ∈ smallComps G L A, x ∈ K ∧ y ∈ K) ∧ y ∈ c ⁻¹' {1}}.encard : ℝ≥0∞) ≤
        ({y | (∃ K ∈ smallComps G L A, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard : ℝ≥0∞)} := by
    have h3 : ∀ K ∈ smallComps G L A, ∀ x ∈ K, (Violates G K c ↔
        ¬({y | (∃ K ∈ smallComps G L A, x ∈ K ∧ y ∈ K) ∧ y ∈ c ⁻¹' {1}}.encard : ℝ≥0∞) = 0 ∧
        ({y | (∃ K ∈ smallComps G L A, x ∈ K ∧ y ∈ K) ∧ y ∈ c ⁻¹' {1}}.encard : ℝ≥0∞) ≤
          ({y | (∃ K ∈ smallComps G L A, x ∈ K ∧ y ∈ K) ∧ y ∈ T}.encard : ℝ≥0∞)) := by
      intro K hK x hx
      have hf := h.finite K hK
      rw [h.inter_eq hK hx, h.inter_eq hK hx, Violates, h1 K hK]
      refine and_congr ?_ ?_
      · rw [ENat.toENNReal_eq_zero, encard_eq_zero, ← Set.ne_empty_iff_nonempty]
      · rw [ENat.toENNReal_le, ← (hf.subset inter_subset_left).cast_ncard_eq, ← (hf.subset inter_subset_left).cast_ncard_eq, Nat.cast_le]
    ext x
    constructor
    · rintro ⟨K, hK, hx, h4⟩; exact ⟨⟨K, hK, hx⟩, (h3 K hK x hx).1 h4⟩
    · rintro ⟨⟨K, hK, hx⟩, h4⟩; exact ⟨K, hK, hx, (h3 K hK x hx).2 h4⟩
  rw [h2]
  have h4 := h.measurable_inter hc1
  have h5 := h.measurable_inter hT
  exact (h.measurableSet_sUnion.mem.and ((h4.eq_const 0).not.and (measurableSet_setOfPred.1 (measurableSet_le h4 h5)))).setOf

/-- The members of `smallComps G L A` that do not satisfy (24) form a Borel family. -/
theorem isFam_noncritical (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hA : MeasurableSet A) :
    R.IsFam (smallComps G L A \ critComps G L A) := by
  have h := isFam_smallComps (L := L) hG hA
  refine isFam_of_subset hG hA (fun K hK => oddComps_subset hK.1.1) ?_
  have h1 : ⋃₀ (smallComps G L A \ critComps G L A) = {x | ∃ K ∈ smallComps G L A, x ∈ K ∧ ∃ c, Violates G K c} := by
    ext x
    constructor
    · rintro ⟨K, ⟨hK, hK'⟩, hx⟩; exact ⟨K, hK, hx, not_critical_iff.1 fun h2 => hK' ⟨hK, h2⟩⟩
    · rintro ⟨K, hK, hx, h2⟩; exact ⟨K, ⟨hK, fun h3 => not_critical_iff.2 h2 h3.2⟩, hx⟩
  rw [h1]
  exact h.measurableSet_exists_choice hφ hφm (fun K _ c c' h2 => violates_congr h2) fun c hc => measurableSet_violates hG hφ hφm hA hc

theorem isFam_critComps (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hA : MeasurableSet A) :
    R.IsFam (critComps G L A) := by
  have h := isFam_smallComps (L := L) hG hA
  refine isFam_of_subset hG hA (fun K hK => oddComps_subset hK.1.1) ?_
  have h1 : ⋃₀ critComps G L A = ⋃₀ smallComps G L A \ ⋃₀ (smallComps G L A \ critComps G L A) := by
    ext x
    constructor
    · rintro ⟨K, hK, hx⟩
      exact ⟨⟨K, hK.1, hx⟩, fun ⟨M, hM, hx'⟩ => hM.2 (h.eq_of_mem hK.1 hM.1 hx hx' ▸ hK)⟩
    · rintro ⟨⟨K, hK, hx⟩, h2⟩
      exact ⟨K, by_contra fun h3 => h2 ⟨K, ⟨hK, h3⟩, hx⟩, hx⟩
  rw [h1]
  exact h.measurableSet_sUnion.diff (isFam_noncritical hG hφ hφm hA).measurableSet_sUnion

end Measurable

end Paper10
