import Paper11.MarkSums
import Paper11.PropSeven

/-!
# Paper 11, Corollary 8 (Sections 6.2 and 6.6)

The slices of a cell have the masses `m n = π(c, z) χ(r n)`, the same in both forests. A probability on the part of the cell with infinite marks describes the
masses of all lifts.
-/

namespace Paper11

open Set Paper3 PartialForests BlockTreeSpec Charges MeasureTheory Filter
open scoped ENNReal

namespace Par

variable (p : Par) (i : Bool)

/-- The mass `m_n(c, z)` of the slice with the number `n + 2`. -/
noncomputable def sliceMass (c : Fin (p.d + 1)) (z : GBox p.g) (n : ℕ) : ℚ := p.prop c z * χ p.d (markNo n)

theorem one_le_d : 1 ≤ p.d := by have := p.three_le; omega

/-- **The probability `ν̄_∞` on `Q_i(c, z)`**: the normalized unmarked measure of the cell, carried over by `ι`. -/
noncomputable def nuInf (c : Fin (p.d + 1)) (z : GBox p.g) : Measure (p.kind i).H :=
  ENNReal.ofReal ((p.d * p.prop c z)⁻¹ : ℚ) • ((p.base i).restrict (p.cell i c z)).map Kind.inf

variable {p i}

theorem sliceMass_pos {c : Fin (p.d + 1)} (hc : c ≠ p.three) (z : GBox p.g) (n : ℕ) : 0 < p.sliceMass c z n :=
  mul_pos (prop_pos hc z) (χ_pos (by have := p.three_le; omega) _)

/-- A relatively clopen subset of `Q_i(c, z)` corresponds to a clopen set of unmarked trees. -/
theorem isClopen_inf_preimage {c : Fin (p.d + 1)} {z : GBox p.g} {V : Set (p.kind i).H} (hV : V ⊆ p.qset i c z)
    (hVc : IsClopen (Subtype.val ⁻¹' V : Set (p.qset i c z))) : IsClopen (Kind.inf ⁻¹' V) ∧ Kind.inf ⁻¹' V ⊆ p.cell i c z := by
  have h1 : Kind.inf ⁻¹' V ⊆ p.cell i c z := fun x hx => (hV hx).1
  refine ⟨?_, h1⟩
  -- the cell is mapped continuously to `Q_i(c, z)`
  let f : p.cell i c z → p.qset i c z := fun x => ⟨Kind.inf x.1, x.2, Kind.inf_mem _⟩
  have hf : Continuous f := (Kind.continuous_inf.comp continuous_subtypeVal).subtype_mk _
  have h2 : Kind.inf ⁻¹' V = Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' V)) := by
    ext x
    constructor
    · intro hx; exact ⟨⟨x, h1 hx⟩, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  rw [h2]
  have h3 := hVc.preimage hf
  exact ⟨(isClopen_cell c z).1.isClosedEmbedding_subtypeVal.isClosedMap _ h3.1, (isClopen_cell c z).2.isOpenEmbedding_subtypeVal.isOpenMap _ h3.2⟩

theorem nuInf_apply {c : Fin (p.d + 1)} {z : GBox p.g} {V : Set (p.kind i).H} (hV : V ⊆ p.qset i c z)
    (hVc : IsClopen (Subtype.val ⁻¹' V : Set (p.qset i c z))) :
    p.nuInf i c z V = ENNReal.ofReal ((p.d * p.prop c z)⁻¹ * p.baseCharge i (Kind.inf ⁻¹' V) : ℚ) := by
  obtain ⟨h1, h2⟩ := isClopen_inf_preimage hV hVc
  -- a relatively clopen subset of a closed set is closed
  have hq : IsClosed (p.qset i c z) := (isClopen_theta c z).1.inter Kind.isClosed_zset
  have h3 : MeasurableSet V := by
    have h4 : V = Subtype.val '' (Subtype.val ⁻¹' V : Set (p.qset i c z)) := by rw [Subtype.image_preimage_coe, inter_eq_right.2 hV]
    rw [h4]
    exact (hq.isClosedEmbedding_subtypeVal.isClosedMap _ hVc.1).measurableSet
  have hd : (0 : ℚ) ≤ (p.d * p.prop c z)⁻¹ := inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  rw [nuInf, smul_apply, Measure.map_apply Kind.continuous_inf.measurable h3, Measure.restrict_apply (Kind.continuous_inf.measurable h3),
    inter_eq_left.2 h2, base_apply h1, smul_eq_mul, ← ENNReal.ofReal_mul (by exact_mod_cast hd), ← Rat.cast_mul]

/-- **Corollary 8.** Let `m_n = π(c, z) χ(r(n))`; the index `n` counts from zero, so `n` stands for `n + 2` in the text.

1. `m_n` is the mass of the slice `n` in both forests. It is a positive rational number. The sum of the `m_n` is `d π(c, z)`, and the sum of the
   `(2 n - 2) m_n` is `π(c, z)` times the rational number `bracket d`; see `hasSum_bracket` and `bracket_values` for this number.
2. `ν̄_∞` is a probability on `Q_i(c, z)`, rational on relatively clopen sets and positive on nonempty ones.
3. For every relatively clopen `V ⊆ Q_i(c, z)` and every `n` the lift of `V` to the slice `n` has the mass `m_n ν̄_∞(V)`.
4. For every clopen `U` in the cell, the measure of `U` is the sum of the measures of its parts in the slices, and for all large `n` the part of `U` in the
   slice `n` is the lift of the part of `U` with infinite marks. -/
theorem corollary8 {c : Fin (p.d + 1)} (hc : c ≠ p.three) (z : GBox p.g) :
    ((∀ n, p.nu i (p.slice i c z (markNo n)) = ENNReal.ofReal (p.sliceMass c z n)) ∧ (∀ n, 0 < p.sliceMass c z n) ∧
      HasSum (fun n => (p.sliceMass c z n : ℝ)) (p.d * p.prop c z : ℚ) ∧
      HasSum (fun n : ℕ => (2 * ((n : ℝ) + 2) - 2) * p.sliceMass c z n) (p.prop c z * bracket p.d : ℚ)) ∧
    (p.nuInf i c z (p.qset i c z) = 1 ∧ p.nuInf i c z (p.qset i c z)ᶜ = 0 ∧
      ∀ V ⊆ p.qset i c z, IsClopen (Subtype.val ⁻¹' V : Set (p.qset i c z)) → IsRat (p.nuInf i c z V) ∧ (V.Nonempty → 0 < p.nuInf i c z V)) ∧
    (∀ V ⊆ p.qset i c z, IsClopen (Subtype.val ⁻¹' V : Set (p.qset i c z)) → ∀ n,
      p.nu i (Kind.lift (Kind.forget '' V) (markNo n)) = ENNReal.ofReal (p.sliceMass c z n) * p.nuInf i c z V) ∧
    ∀ U ⊆ p.theta i c z, IsClopen U → p.nu i U = ∑' n, p.nu i (U ∩ p.slice i c z (markNo n)) ∧
      ∀ᶠ n in atTop, U ∩ p.slice i c z (markNo n) = Kind.lift (Kind.forget '' (U ∩ p.qset i c z)) (markNo n) := by
  have hπ := prop_pos hc z
  have hd : (0 : ℚ) < p.d := by have := p.one_le_d; exact_mod_cast this
  have hdπ : (0 : ℚ) < p.d * p.prop c z := mul_pos hd hπ
  have himg : ∀ {V : Set (p.kind i).H}, V ⊆ p.qset i c z → Kind.inf ⁻¹' V = Kind.forget '' V := fun {V} hV => by
    rw [inf_preimage, inter_eq_left.2 fun q hq => (hV hq).2]
  have huniv : p.nuInf i c z (p.qset i c z) = 1 := by
    rw [nuInf_apply subset_rfl (by rw [Subtype.coe_preimage_self]; exact isClopen_univ)]
    have h1 : Kind.inf ⁻¹' p.qset i c z = p.cell i c z := by ext x; exact ⟨fun h => h.1, fun h => ⟨h, Kind.inf_mem x⟩⟩
    rw [h1, baseCharge_cell, inv_mul_cancel₀ hdπ.ne', Rat.cast_one, ENNReal.ofReal_one]
  refine ⟨⟨fun n => proposition7_four c z _, sliceMass_pos hc z, ?_, ?_⟩, ⟨huniv, ?_, fun V hV hVc => ⟨?_, fun hne => ?_⟩⟩, fun V hV hVc n => ?_,
    fun U hU hUc => ⟨?_, ?_⟩⟩
  · have h1 := (hasSum_slices p.one_le_d).1.mul_left (p.prop c z : ℝ)
    convert h1 using 1
    · funext n; rw [sliceMass]; push_cast; rfl
    · push_cast; ring
  · have h1 := (hasSum_slices p.one_le_d).2.2.mul_left (p.prop c z : ℝ)
    convert h1 using 1
    · funext n; rw [sliceMass]; push_cast; ring
    · push_cast; rfl
  · have hq : IsClosed (p.qset i c z) := (isClopen_theta c z).1.inter Kind.isClosed_zset
    rw [nuInf, smul_apply, Measure.map_apply Kind.continuous_inf.measurable hq.measurableSet.compl,
      Measure.restrict_apply (Kind.continuous_inf.measurable hq.measurableSet.compl)]
    rw [show Kind.inf ⁻¹' (p.qset i c z)ᶜ ∩ p.cell i c z = ∅ from eq_empty_iff_forall_notMem.2 fun x hx => hx.1 ⟨hx.2, Kind.inf_mem x⟩, measure_empty, smul_zero]
  · rw [nuInf_apply hV hVc]
    exact ⟨_, mul_nonneg (inv_nonneg.2 hdπ.le) (baseCharge_nonneg (isClopen_inf_preimage hV hVc).1), rfl⟩
  · rw [nuInf_apply hV hVc, ENNReal.ofReal_pos]
    obtain ⟨q, hq⟩ := hne
    have h1 : (Kind.inf ⁻¹' V).Nonempty := ⟨Kind.forget q, by rw [mem_preimage, Kind.inf_forget (hV hq).2]; exact hq⟩
    exact_mod_cast mul_pos (inv_pos.2 hdπ) (baseCharge_pos (isClopen_inf_preimage hV hVc).1 h1)
  · obtain ⟨h1, h2⟩ := isClopen_inf_preimage hV hVc
    have h3 : (0 : ℚ) ≤ χ p.d (markNo n) / p.d := div_nonneg (χ_pos p.one_le_d _).le hd.le
    rw [← himg hV, proposition7_three h1.2.measurableSet h2, base_apply h1, nuInf_apply hV hVc, ← ENNReal.ofReal_mul (by exact_mod_cast h3),
      ← ENNReal.ofReal_mul (by exact_mod_cast (sliceMass_pos hc z n).le), ← Rat.cast_mul, ← Rat.cast_mul]
    congr 2
    rw [sliceMass]
    field_simp
  · have h1 : p.nu i U = p.nu i (⋃ n, U ∩ p.slice i c z (markNo n)) := by
      refine le_antisymm ?_ (measure_mono (iUnion_subset fun n => inter_subset_left))
      have h2 : U ⊆ (⋃ n, U ∩ p.slice i c z (markNo n)) ∪ Kind.zset := fun q hq => by
        have h3 := hU hq
        rw [theta_eq] at h3
        rcases h3 with h3 | h3
        · exact Or.inr h3.2
        · obtain ⟨r, hr⟩ := mem_iUnion.1 h3
          obtain ⟨n, hn⟩ := exists_markNo r
          exact Or.inl (mem_iUnion.2 ⟨n, hq, by rw [hn]; exact hr⟩)
      refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [proposition7_one.2.2.1, add_zero]
    rw [h1, measure_iUnion (fun n m hnm => ?_) fun n => (hUc.inter (isClopen_slice c z _)).2.measurableSet]
    exact (slice_disjoint fun h => hnm (markNo_injective h)).mono inter_subset_right inter_subset_right
  · obtain ⟨b, hb⟩ := proposition7_five hUc hU
    filter_upwards [eventually_gt_atTop (2 * b + 1).toNat] with n hn
    rw [hb _ (lt_abs_markNo (by omega)), inf_preimage]
    congr 2
    ext q
    exact ⟨fun h => ⟨h.1, hU h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end Par

end Paper11
