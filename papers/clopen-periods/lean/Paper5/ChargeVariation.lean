import Paper5.ChargeSeparation

/-!
# Unbounded variation (§3.1)

For a charge bounded above on individual clopen sets, take its positive
part and normalize it. This gives the contrapositive even for partitions
consisting of just two nonempty clopen sets.
-/

noncomputable section
namespace Paper5.ClopenCharge

open TopologicalSpace
variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X]

def positivePart (μ : ClopenCharge Γ X ℝ) (U : Clopens X) : ℝ :=
  sSup (μ.val '' Set.Iic U)

variable (μ : ClopenCharge Γ X ℝ) {b : ℝ}

theorem positivePart_le (U : Clopens X) (a : ℝ) (h : ∀ V ≤ U, μ.val V ≤ a) :
    μ.positivePart U ≤ a :=
  csSup_le ⟨_, ⊥, Set.mem_Iic.mpr bot_le, rfl⟩ (by rintro _ ⟨V, hV, rfl⟩; exact h V hV)

theorem le_positivePart (hb : ∀ U, μ.val U ≤ b) {U V : Clopens X} (h : V ≤ U) :
    μ.val V ≤ μ.positivePart U :=
  le_csSup ⟨b, by rintro _ ⟨W, _, rfl⟩; exact hb W⟩ ⟨V, h, rfl⟩

theorem positivePart_add (hb : ∀ U, μ.val U ≤ b) {U V : Clopens X} (hd : Disjoint U V) :
    μ.positivePart (U ⊔ V) = μ.positivePart U + μ.positivePart V := by
  apply le_antisymm
  · apply positivePart_le
    intro W hW
    have h : μ.val W = μ.val (W ⊓ U) + μ.val (W ⊓ V) := by
      rw [← μ.add _ _ (hd.mono inf_le_right inf_le_right),
        ← inf_sup_left, inf_eq_left.mpr hW]
    rw [h]
    exact add_le_add (μ.le_positivePart hb inf_le_right) (μ.le_positivePart hb inf_le_right)
  · apply le_sub_iff_add_le.mp
    apply positivePart_le
    intro A hA
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    apply le_sub_iff_add_le.mp
    apply positivePart_le
    intro B hB
    rw [le_sub_iff_add_le, ← μ.add _ _ (hd.symm.mono hB hA)]
    exact μ.le_positivePart hb (sup_le (hB.trans le_sup_right) (hA.trans le_sup_left))

def pre (g : Γ) (U : Clopens X) : Clopens X :=
  ⟨(g • ·) ⁻¹' (U : Set X), U.isClopen.preimage (continuous_const_smul g)⟩

theorem positivePart_inv (g : Γ) (U : Clopens X) :
    μ.positivePart (pre g U) = μ.positivePart U := by
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨V, hv, rfl⟩
    refine ⟨pre g⁻¹ V, ?_, μ.inv _ _⟩
    intro x hx
    have h : g • g⁻¹ • x ∈ U := hv hx
    exact (smul_inv_smul g x) ▸ h
  · rintro ⟨V, hv, rfl⟩
    exact ⟨pre g V, fun _ hx => hv hx, μ.inv _ _⟩

theorem positive_of_bounded (hb : ∀ U, μ.val U ≤ b) :
    ∃ ν : ClopenCharge Γ X ℝ, ∀ U, 0 ≤ ν.val U := by
  have hp : 0 < μ.positivePart ⊤ :=
    lt_of_lt_of_le (μ.unit ▸ (show (0 : ℝ) < 1 from one_pos)) (μ.le_positivePart hb le_rfl)
  refine ⟨⟨fun U => μ.positivePart U / μ.positivePart ⊤, div_self hp.ne', ?_, ?_⟩, ?_⟩
  · intro U V hd
    rw [μ.positivePart_add hb hd, add_div]
  · intro g U
    exact congrArg (· / μ.positivePart ⊤) (μ.positivePart_inv g U)
  · intro U
    apply div_nonneg _ hp.le
    rw [← μ.empty]
    exact μ.le_positivePart hb bot_le

variable [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

theorem unbounded (h : ¬HasInvariantProbability Γ X) (b : ℝ) : ∃ U, b < μ.val U := by
  by_contra! hb
  obtain ⟨ν, hv⟩ := μ.positive_of_bounded hb
  obtain ⟨f, hf, hp⟩ := positive_of_no_probability h
  have hn : 0 ≤ ν.toCharge.val (f - 1) := by
    rw [formula]
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨x, rfl⟩ := mem_values.mp hi
    have hx : 0 ≤ (f - 1) x := sub_nonneg.mpr (hp x)
    rw [zsmul_eq_mul]
    exact mul_nonneg (Int.cast_nonneg hx) (hv _)
  have he : ν.toCharge.val f = 0 := ν.toCharge.differences_le_ker hf
  rw [map_sub, he, ν.toCharge.unit] at hn
  norm_num at hn

theorem unbounded_variation (h : ¬HasInvariantProbability Γ X) (b : ℝ) :
    ∃ U V : Clopens X, U ≠ ⊥ ∧ V ≠ ⊥ ∧ Disjoint U V ∧ U ⊔ V = ⊤ ∧
      b < |μ.val U| + |μ.val V| := by
  obtain ⟨U, hu⟩ := μ.unbounded h (max b 1)
  have ho : 1 < μ.val U := lt_of_le_of_lt (le_max_right _ _) hu
  refine ⟨U, Uᶜ, ?_, ?_, disjoint_compl_right, sup_compl_eq_top, ?_⟩
  · intro he
    rw [he, μ.empty] at ho
    norm_num at ho
  · intro he
    rw [compl_eq_bot.mp he, μ.unit] at ho
    exact (lt_irrefl _ ho)
  · exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hu)
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))

end Paper5.ClopenCharge
