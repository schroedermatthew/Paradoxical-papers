import Paper4.Construction

/-!
# Paper 4: the center in the other rows (Section 5.6)

The ball `C` at the center has to be covered in each row other than zero, and only the points of `C` are available. Three
rotations for each row cover everything outside of a smaller ball `C'`. In one of the rows `C'` is its own source. In every
other row it comes from a small ball `H j` around a multiple of `z₀` by a translation. If the balls `H j` are small, then the graph
of the rotations still expands without them.
-/

namespace Paper4

open MulAction FreeGroup Topology

/-- There are arbitrarily small positive numbers with an irrational square. -/
theorem exists_irrational_sq {a : ℝ} (ha : 0 < a) : ∃ ρ, 0 < ρ ∧ ρ < a ∧ Irrational (ρ ^ 2) := by
  obtain ⟨x, hx, h0, h1⟩ := exists_irrational_btwn (show (0 : ℝ) < a ^ 2 by positivity)
  refine ⟨Real.sqrt x, Real.sqrt_pos.2 h0, ?_, by rwa [Real.sq_sqrt h0.le]⟩
  rw [Real.sqrt_lt' ha]
  exact h1

namespace RotationData

variable {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : RotationData V}

/-- **The choice of the small balls for the center.** -/
theorem Good.exists_center (hS : S.Good) [Finite J] [Nonempty J] (j₀ : J) {w : Rot J →* FreeGroup Bool}
    (hw : Function.Injective w) (hw₀ : ∀ g, S.rot (w g) S.z₀ = S.z₀ → g = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (μ : {j : J // j ≠ j₀} → ℚ) (ρ' : ℝ), 0 < ρ' ∧ ρ' < ρ ∧ Irrational (ρ' ^ 2) ∧
      (∀ j, {x : V | ‖x - (μ j : ℝ) • S.z₀‖ < ρ'} ⊆ {x | ‖x‖ < ρ} \ {x | ‖x‖ < ρ'}) ∧
      (∀ j j' x, ‖x - (μ j : ℝ) • S.z₀‖ < ρ' → ‖x - (μ j' : ℝ) • S.z₀‖ < ρ' → j = j') ∧
      letI := actionOf (S.rot.comp w)
      Expands (innerSources {x : V | ‖x‖ < ρ} {x | ‖x‖ < ρ'} fun j => {x | ‖x - (μ j : ℝ) • S.z₀‖ < ρ'})
        (fun _ : J => {x : V | ‖x‖ < ρ} \ {x | ‖x‖ < ρ'}) Prod.fst (fun p : J × Fin 3 => Paper4.rot p.1 p.2)
        (1 + 1 / 3) := by
  classical
  have hz : 0 < ‖S.z₀‖ := norm_pos_iff.2 fun h => hS.z₀_ne (by rw [h, map_zero])
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {j : J // j ≠ j₀}
  obtain ⟨μ₀, hμ₀, hμ₀'⟩ := exists_rat_btwn (show (0 : ℝ) < ρ / (2 * ‖S.z₀‖) by positivity)
  have hμ₀q : (0 : ℚ) < μ₀ := by exact_mod_cast hμ₀
  let μ : {j : J // j ≠ j₀} → ℚ := fun j => μ₀ / ((e j : ℕ) + 1)
  have hμ : ∀ j, (0 : ℝ) < μ j := fun j => by
    have : (0 : ℚ) < μ j := by positivity
    exact_mod_cast this
  have hμle : ∀ j, (μ j : ℝ) * ‖S.z₀‖ < ρ / 2 := fun j => by
    have h1 : (μ j : ℝ) ≤ μ₀ := by
      have : μ j ≤ μ₀ := div_le_self hμ₀q.le (by
        have : (0 : ℚ) ≤ (e j : ℕ) := Nat.cast_nonneg _
        linarith)
      exact_mod_cast this
    have h2 : (μ₀ : ℝ) * ‖S.z₀‖ < ρ / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hμ₀'
      linarith
    exact (mul_le_mul_of_nonneg_right h1 hz.le).trans_lt h2
  have hμne : ∀ j j', j ≠ j' → (μ j : ℝ) - μ j' ≠ 0 := by
    intro j j' hj h1
    have h2 : μ j = μ j' := by exact_mod_cast sub_eq_zero.1 h1
    have h3 : ((e j : ℕ) + 1 : ℚ) = (e j' : ℕ) + 1 := by
      have h4 : μ₀ / ((e j : ℕ) + 1 : ℚ) = μ₀ / ((e j' : ℕ) + 1) := h2
      have h5 := hμ₀q.ne'
      field_simp at h4
      linarith
    have h4 : (e j : ℕ) = e j' := by exact_mod_cast add_right_cancel h3
    exact hj (e.injective (Fin.ext h4))
  -- the lower bounds
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_le (F := {g | g ∈ words J 4 ∧ g ≠ 1})
    ((finite_words _).subset fun g hg => hg.1) (fun g => ‖S.rot (w g) S.z₀ - S.z₀‖) fun g hg =>
      norm_pos_iff.2 (sub_ne_zero.2 fun h1 => hg.2 (hw₀ g h1))
  obtain ⟨m₁, hm₁, h₁⟩ := exists_pos_forall_le (Set.finite_univ (α := {j : J // j ≠ j₀}))
    (fun j => (μ j : ℝ) * min δ ‖S.z₀‖) fun j _ => mul_pos (hμ j) (lt_min hδ hz)
  obtain ⟨m₂, hm₂, h₂⟩ := exists_pos_forall_le
    (F := {p : {j : J // j ≠ j₀} × {j : J // j ≠ j₀} | p.1 ≠ p.2}) (Set.toFinite _)
    (fun p => |(μ p.1 : ℝ) - μ p.2| * ‖S.z₀‖) fun p hp => mul_pos (abs_pos.2 (hμne _ _ hp)) hz
  obtain ⟨ρ', hρ', hlt, hirr⟩ := exists_irrational_sq (show 0 < min (min (m₁ / 2) (m₂ / 2)) (ρ / 2) by positivity)
  have l1 : 2 * ρ' < m₁ := by
    have := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have l2 : 2 * ρ' < m₂ := by
    have := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have l3 : ρ' < ρ / 2 := hlt.trans_le (min_le_right _ _)
  have hnorm : ∀ j (x : V), ‖x - (μ j : ℝ) • S.z₀‖ < ρ' → |‖x‖ - μ j * ‖S.z₀‖| < ρ' := fun j x hx => by
    have h3 := abs_norm_sub_norm_le x ((μ j : ℝ) • S.z₀)
    rw [norm_smul, Real.norm_of_nonneg (hμ j).le] at h3
    exact h3.trans_lt hx
  have hsame : ∀ j j' (x y : V), ‖x - (μ j : ℝ) • S.z₀‖ < ρ' → ‖y - (μ j' : ℝ) • S.z₀‖ < ρ' → ‖x‖ = ‖y‖ → j = j' := by
    intro j j' x y hx hy hxy
    by_contra hj
    have h3 := h₂ (j, j') hj
    have h4 := abs_lt.1 (hnorm j x hx)
    have h5 := abs_lt.1 (hnorm j' y hy)
    rw [← hxy] at h5
    have h6 : |(μ j : ℝ) - μ j'| * ‖S.z₀‖ < 2 * ρ' := by
      rw [← abs_of_pos hz, ← abs_mul, abs_lt]
      constructor <;> nlinarith
    change m₂ ≤ |(μ j : ℝ) - μ j'| * ‖S.z₀‖ at h3
    linarith
  have hsub : ∀ j, {x : V | ‖x - (μ j : ℝ) • S.z₀‖ < ρ'} ⊆ {x | ‖x‖ < ρ} \ {x | ‖x‖ < ρ'} := by
    intro j x hx
    have h3 := abs_lt.1 (hnorm j x hx)
    have h4 := hμle j
    have h5 : m₁ ≤ μ j * ‖S.z₀‖ := (h₁ j trivial).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hμ j).le)
    refine ⟨?_, fun h6 => ?_⟩
    · change ‖x‖ < ρ
      linarith
    · change ‖x‖ < ρ' at h6
      linarith
  refine ⟨μ, ρ', hρ', by linarith, hirr, hsub, fun j j' x hx hx' => hsame j j' x x hx hx' rfl, ?_⟩
  letI := actionOf (S.rot.comp w)
  have hsm : ∀ (g : Rot J) (x : V), g • x = S.rot (w g) x := fun _ _ => rfl
  refine expands_holes (fun g x hx => ?_) (fun x hx => ?_) (Apart.rowApart ?_)
  · change ‖S.rot (w g) x‖ < ρ ∧ ¬‖S.rot (w g) x‖ < ρ'
    rw [LinearIsometryEquiv.norm_map]
    exact hx
  · have hx0 : x ≠ 0 := by
      rintro rfl
      refine hx.2 ?_
      change ‖(0 : V)‖ < ρ'
      rw [norm_zero]
      exact hρ'
    refine isCyclic_of_commute fun g hg g' hg' => hw ?_
    rw [_root_.map_mul, _root_.map_mul]
    exact hS.comm x hx0 _ _ hg hg'
  · rintro g hg x ⟨j, hj⟩ ⟨j', hj'⟩
    change ‖x - (μ j : ℝ) • S.z₀‖ < ρ' at hj
    change ‖S.rot (w g) x - (μ j' : ℝ) • S.z₀‖ < ρ' at hj'
    have h3 : j = j' := hsame j j' x _ hj hj' (LinearIsometryEquiv.norm_map _ _).symm
    subst h3
    have h4 : g = 1 := by
      by_contra h5
      have h6 := hδ' g ⟨hg, h5⟩
      have h7 : (μ j : ℝ) * ‖S.rot (w g) S.z₀ - S.z₀‖ = ‖S.rot (w g) ((μ j : ℝ) • S.z₀) - (μ j : ℝ) • S.z₀‖ := by
        rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (hμ j).le]
      have h8 : ‖S.rot (w g) ((μ j : ℝ) • S.z₀) - (μ j : ℝ) • S.z₀‖ < 2 * ρ' := by
        have h9 : S.rot (w g) ((μ j : ℝ) • S.z₀) - (μ j : ℝ) • S.z₀ =
            -(S.rot (w g) (x - (μ j : ℝ) • S.z₀)) + (S.rot (w g) x - (μ j : ℝ) • S.z₀) := by
          rw [map_sub]
          abel
        rw [h9]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_neg, LinearIsometryEquiv.norm_map]
        linarith
      have h9 : m₁ ≤ μ j * δ := (h₁ j trivial).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hμ j).le)
      have h10 := mul_le_mul_of_nonneg_left h6 (hμ j).le
      linarith
    rw [h4]
    exact Subgroup.one_mem _

end RotationData

end Paper4
