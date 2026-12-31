import Paper4.Lemma6
import Paper4.CenterRows
import Paper4.Equidecomposition

/-!
# Paper 4: Proposition 18 (a linear bound for clopen sets of rational points)
-/

namespace Paper4

open MulAction FreeGroup Topology

variable {n : ℕ}

/-- **Statement (91).** Suppose that `M` motions take a rational ball in `Q` to sets that cover `P`. Then there are `4 M` motions such
that every finite subset `F` of `P` has at least `(1 + η) |F|` neighbors in `Q`, where `η` is the smaller of `1 / 3` and `1 / M`. For each
of the `M` motions there are three free rotations and one translation, and the translation is needed only for the center of the ball. -/
theorem exists_expanding_motions (hn : 3 ≤ n) {P Q : Set (ratPoints (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ ratPoints (Fin n)) {r : ℝ} (hr : 0 < r)
    (hQ : ∀ x : ratPoints (Fin n), ‖(x : EuclideanSpace ℝ (Fin n)) - c‖ < r → x ∈ Q) {M : ℕ} (h : Fin M → ratMotions n)
    (hP : ∀ x ∈ P, ∃ j, ‖(((h j)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) - c‖ < r) :
    ∃ u : Fin M × Fin 4 → ratMotions n, ExpandsInto P Q u (min (1 / 3) (1 / (M : ℝ))) := by
  classical
  obtain ⟨S, hS, hR⟩ := RotationData.exists_good hn
  obtain ⟨w, hw, -, hwz⟩ := hS.exists_block (Fin M) (z := fun _ => S.z₀) fun _ => hS.z₀_ne
  have hw₀ : ∀ g, S.rot (w g) S.z₀ = S.z₀ → g = 1 := fun g hg => hwz g 0 hg
  have hz : 0 < ‖S.z₀‖ := norm_pos_iff.2 fun h => hS.z₀_ne (by rw [h, map_zero])
  -- the points `μ j • z₀` that are reserved for the centers
  obtain ⟨μ₀, hμ₀, hμ₀'⟩ := exists_rat_btwn (show (0 : ℝ) < r / ‖S.z₀‖ by positivity)
  have hμ₀q : (0 : ℚ) < μ₀ := by exact_mod_cast hμ₀
  let μ : Fin M → ℚ := fun j => μ₀ / ((j : ℕ) + 1)
  have hμ : ∀ j, (0 : ℝ) < μ j := fun j => by
    have : (0 : ℚ) < μ j := by positivity
    exact_mod_cast this
  have hμle : ∀ j, ‖(μ j : ℝ) • S.z₀‖ < r := fun j => by
    have h1 : (μ j : ℝ) ≤ μ₀ := by
      have : μ j ≤ μ₀ := div_le_self hμ₀q.le (by
        have : (0 : ℚ) ≤ (j : ℕ) := Nat.cast_nonneg _
        linarith)
      exact_mod_cast this
    rw [norm_smul, Real.norm_of_nonneg (hμ j).le]
    rw [lt_div_iff₀ hz] at hμ₀'
    exact (mul_le_mul_of_nonneg_right h1 hz.le).trans_lt hμ₀'
  have hμinj : ∀ j j', ‖(μ j : ℝ) • S.z₀‖ = ‖(μ j' : ℝ) • S.z₀‖ → j = j' := by
    intro j j' e
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hμ j).le, Real.norm_of_nonneg (hμ j').le] at e
    have h2 : μ j = μ j' := by exact_mod_cast mul_right_cancel₀ hz.ne' e
    have h3 : ((j : ℕ) + 1 : ℚ) = (j' : ℕ) + 1 := by
      have h4 : μ₀ / ((j : ℕ) + 1 : ℚ) = μ₀ / ((j' : ℕ) + 1) := h2
      have h5 := hμ₀q.ne'
      field_simp at h4
      linarith
    have h4 : (j : ℕ) = j' := by exact_mod_cast add_right_cancel h3
    exact Fin.ext h4
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | ∃ j, x = (μ j : ℝ) • S.z₀}
  let T : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ < r ∧ x ≠ 0}
  -- the motions
  let u : Fin M × Fin 4 → ratMotions n := fun p =>
    if hp : (p.2 : ℕ) < 3 then
      RotationData.Rational.shift hc * (hR.rotMotion (w (rot p.1 ⟨p.2, hp⟩)))⁻¹ * (RotationData.Rational.shift hc)⁻¹ * (h p.1)⁻¹
    else RotationData.Rational.shift (ratPoints_smul (μ p.1) hR.z₀_mem) * (h p.1)⁻¹
  -- positions relative to the center
  let y : Fin M → ratPoints (Fin n) → EuclideanSpace ℝ (Fin n) := fun j x =>
    (((h j)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) - c
  have hu₁ : ∀ (j : Fin M) (k : Fin 3) (x : ratPoints (Fin n)), ((u (j, ⟨k, by omega⟩) • x : ratPoints (Fin n)) :
      EuclideanSpace ℝ (Fin n)) - c = (S.rot (w (rot j k))).symm (y j x) := by
    intro j k x
    have h1 : u (j, ⟨k, by omega⟩) = RotationData.Rational.shift hc * (hR.rotMotion (w (rot j k)))⁻¹ *
        (RotationData.Rational.shift hc)⁻¹ * (h j)⁻¹ := dif_pos k.2
    rw [h1, mul_smul, mul_smul, mul_smul]
    change (S.rot (w (rot j k))).symm ((((RotationData.Rational.shift hc)⁻¹ • (h j)⁻¹ • x : ratPoints (Fin n)) :
      EuclideanSpace ℝ (Fin n))) + c - c = _
    rw [add_sub_cancel_right, ratAction_coe, RotationData.Rational.shift_inv_smul]
  have hu₂ : ∀ (j : Fin M) (x : ratPoints (Fin n)), ((u (j, 3) • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) - c =
      y j x + (μ j : ℝ) • S.z₀ := by
    intro j x
    have h1 : u (j, 3) = RotationData.Rational.shift (ratPoints_smul (μ j) hR.z₀_mem) * (h j)⁻¹ := dif_neg (by simp)
    rw [h1, mul_smul]
    change (((h j)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) + (μ j : ℝ) • S.z₀ - c =
      (((h j)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) - c + (μ j : ℝ) • S.z₀
    abel
  -- the expansion for the nonzero points
  letI := actionOf (S.rot.comp w)
  have hsm : ∀ (g : Rot (Fin M)) (x : EuclideanSpace ℝ (Fin n)), g • x = S.rot (w g) x := fun _ _ => rfl
  have hsm' : ∀ (g : Rot (Fin M)) (x : EuclideanSpace ℝ (Fin n)), g⁻¹ • x = (S.rot (w g)).symm x := fun g x => by
    rw [inv_smul_eq_iff, hsm, LinearIsometryEquiv.apply_symm_apply]
  have hT : ∀ (g : Rot (Fin M)), ∀ x ∈ T, g • x ∈ T := fun g x hx => by
    refine ⟨?_, fun h0 => hx.2 ((S.rot (w g)).map_eq_zero_iff.1 h0)⟩
    rw [hsm, LinearIsometryEquiv.norm_map]
    exact hx.1
  have hcyc : ∀ x ∈ T, IsCyclic (stabilizer (Rot (Fin M)) x) := fun x hx => by
    refine isCyclic_of_commute fun g hg g' hg' => hw ?_
    rw [_root_.map_mul, _root_.map_mul]
    exact hS.comm x hx.2 _ _ hg hg'
  have hA : Apart (Fin M) 4 A := by
    rintro g - x ⟨j, rfl⟩ ⟨j', hj'⟩
    rw [hsm] at hj'
    have h1 : j = j' := hμinj j j' (by rw [← hj', LinearIsometryEquiv.norm_map])
    subst h1
    rw [map_smul] at hj'
    rw [hw₀ g (smul_right_injective _ (hμ j).ne' hj')]
    exact Subgroup.one_mem _
  refine ⟨u, fun F N hF hN => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  obtain ⟨x₀, hx₀⟩ := hFne
  haveI : Nonempty (Fin M) := ⟨(hP x₀ (hF x₀ hx₀)).choose⟩
  choose! j hj using hP
  have hyr : ∀ x ∈ F, ‖y (j x) x‖ < r := fun x hx => hj x (hF x hx)
  -- the point is determined by its number and its position
  have hinj : ∀ x x', j x = j x' → y (j x) x = y (j x') x' → x = x' := by
    intro x x' h1 h2
    rw [h1] at h2
    have h3 : (h (j x'))⁻¹ • x = (h (j x'))⁻¹ • x' := Subtype.ext (sub_left_injective h2)
    exact smul_left_cancel _ h3
  let N' : Finset (EuclideanSpace ℝ (Fin n)) := N.image fun p : ratPoints (Fin n) => (p : EuclideanSpace ℝ (Fin n)) - c
  have hN'card : N'.card ≤ N.card := Finset.card_image_le
  have hmem₁ : ∀ x ∈ F, ∀ k, (rot (j x) k)⁻¹ • y (j x) x ∈ N' := fun x hx k => by
    rw [hsm', ← hu₁]
    refine Finset.mem_image_of_mem _ (hN x hx _ (hQ _ ?_))
    rw [hu₁, LinearIsometryEquiv.norm_map]
    exact hyr x hx
  have hmem₂ : ∀ x ∈ F, y (j x) x = 0 → (μ (j x) : ℝ) • S.z₀ ∈ N' := fun x hx h0 => by
    have h1 := hu₂ (j x) x
    rw [h0, zero_add] at h1
    rw [← h1]
    refine Finset.mem_image_of_mem _ (hN x hx _ (hQ _ ?_))
    rw [h1]
    exact hμle _
  let F₀ := F.filter fun x => y (j x) x = 0
  let F₁ := F.filter fun x => y (j x) x ≠ 0
  have hF₀₁ : F₀.card + F₁.card = F.card := Finset.card_filter_add_card_filter_not _
  let F' : Finset (Fin M × EuclideanSpace ℝ (Fin n)) := F₁.image fun x => (j x, y (j x) x)
  have hF' : F'.card = F₁.card := Finset.card_image_of_injective _ fun x x' h1 =>
    hinj x x' (Prod.mk.inj h1).1 (Prod.mk.inj h1).2
  let X₁ := N'.filter fun x => x ∈ T \ A
  let X₂ := N'.filter fun x => x ∈ A
  let X₃ := N'.filter fun x => x = 0
  have hX₁ : (1 + 1 / 3 : ℝ) * F₁.card ≤ X₁.card := by
    rw [← hF']
    refine (expands_holes hT hcyc hA.rowApart).target F' X₁ ?_ ?_
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨hx, hx0⟩ := Finset.mem_filter.1 hx
      exact ⟨hyr x hx, hx0⟩
    · rintro q hq ⟨i, k⟩ hi hik
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      obtain rfl : i = j x := hi
      exact Finset.mem_filter.2 ⟨hmem₁ x (Finset.mem_filter.1 hx).1 k, hik⟩
  have hX₂ : F₀.card ≤ X₂.card := by
    refine Finset.card_le_card_of_injOn (fun x => (μ (j x) : ℝ) • S.z₀) (fun x hx => ?_) fun x hx x' hx' e => ?_
    · obtain ⟨hx, hx0⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hmem₂ x hx hx0, j x, rfl⟩
    · have h1 : j x = j x' := hμinj _ _ (congrArg Norm.norm e)
      exact hinj x x' h1 ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm)
  have hX₃ : F₀.Nonempty → 1 ≤ X₃.card := by
    rintro ⟨x, hx⟩
    obtain ⟨hx, hx0⟩ := Finset.mem_filter.1 hx
    refine Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨?_, rfl⟩⟩
    have h1 := hmem₁ x hx 0
    rwa [hx0, hsm', map_zero] at h1
  have hA0 : ∀ x ∈ A, x ≠ 0 := by
    rintro x ⟨i, rfl⟩ h0
    rw [smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact (hμ i).ne' h0
    · rw [h0, norm_zero] at hz
      exact lt_irrefl _ hz
  have hsum : X₁.card + X₂.card + X₃.card ≤ N'.card := by
    have h1 : Disjoint X₁ X₂ := Finset.disjoint_filter.2 fun x _ hx hx' => hx.2 hx'
    have h2 : Disjoint (X₁ ∪ X₂) X₃ := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h0 : x = 0 := (Finset.mem_filter.1 hx').2
      rcases Finset.mem_union.1 hx with hx | hx
      · exact (Finset.mem_filter.1 hx).2.1.2 h0
      · exact hA0 x (Finset.mem_filter.1 hx).2 h0
    rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _))
  have hF₀M : F₀.card ≤ M := by
    have h1 : F₀.card ≤ (Finset.univ : Finset (Fin M)).card :=
      Finset.card_le_card_of_injOn j (fun _ _ => Finset.mem_univ _) fun x hx x' hx' e =>
        hinj x x' e ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm)
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  -- the numbers
  have e1 : (F.card : ℝ) = F₀.card + F₁.card := by exact_mod_cast hF₀₁.symm
  have e2 : (F₀.card : ℝ) ≤ X₂.card := by exact_mod_cast hX₂
  have e3 : (X₁.card : ℝ) + X₂.card + X₃.card ≤ N.card := by exact_mod_cast hsum.trans hN'card
  have e4 : (F₀.card : ℝ) ≤ M := by exact_mod_cast hF₀M
  have p0 : (0 : ℝ) ≤ F₀.card := Nat.cast_nonneg _
  have p1 : (0 : ℝ) ≤ F₁.card := Nat.cast_nonneg _
  have hM : (0 : ℝ) < M := by exact_mod_cast (j x₀).pos
  set η : ℝ := min (1 / 3) (1 / (M : ℝ)) with hη
  have h1 : η * F₁.card ≤ 1 / 3 * F₁.card := mul_le_mul_of_nonneg_right (min_le_left _ _) p1
  have h2 : η * F₀.card ≤ X₃.card := by
    rcases F₀.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have h3 : (1 : ℝ) ≤ X₃.card := by exact_mod_cast hX₃ h0
      have h4 : η * F₀.card ≤ 1 / (M : ℝ) * F₀.card := mul_le_mul_of_nonneg_right (min_le_right _ _) p0
      have h5 : 1 / (M : ℝ) * F₀.card ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hM]
        linarith
      linarith
  rw [e1]
  linarith

/-- **Proposition 18.** Let `P` and `Q` be clopen sets of rational points. Suppose that `M` images of a rational ball in `Q` cover
`P`, and that `M'` images of a rational ball in `P` cover `Q`. Then `P` and `Q` are equidecomposable with at most `4 (M + M')`
clopen pieces. The two sets are not empty, because they contain the centers of the balls, and they are bounded, because finitely many balls
cover them. -/
theorem proposition18 (hn : 3 ≤ n) {P Q : Set (ratPoints (Fin n))} (hPc : IsClopen P) (hQc : IsClopen Q)
    {c c' : EuclideanSpace ℝ (Fin n)} (hc : c ∈ ratPoints (Fin n)) (hc' : c' ∈ ratPoints (Fin n)) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hQ : ∀ x : ratPoints (Fin n), ‖(x : EuclideanSpace ℝ (Fin n)) - c‖ < r → x ∈ Q)
    (hP : ∀ x : ratPoints (Fin n), ‖(x : EuclideanSpace ℝ (Fin n)) - c'‖ < r' → x ∈ P) {M M' : ℕ}
    (h : Fin M → ratMotions n)
    (hcov : ∀ x ∈ P, ∃ j, ‖(((h j)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) - c‖ < r)
    (h' : Fin M' → ratMotions n)
    (hcov' : ∀ x ∈ Q, ∃ j, ‖(((h' j)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) - c'‖ < r') :
    Equidecomposable (ratMotions n) IsClopen P Q (4 * (M + M')) := by
  obtain ⟨u, hu⟩ := exists_expanding_motions hn hc hr hQ h hcov
  obtain ⟨u', hu'⟩ := exists_expanding_motions hn hc' hr' hP h' hcov'
  -- the center of one ball belongs to a set that images of the other ball cover
  have hM : (0 : ℝ) < M := by
    exact_mod_cast (hcov ⟨c', hc'⟩ (hP _ (by rw [sub_self, norm_zero]; exact hr'))).choose.pos
  have hM' : (0 : ℝ) < M' := by
    exact_mod_cast (hcov' ⟨c, hc⟩ (hQ _ (by rw [sub_self, norm_zero]; exact hr))).choose.pos
  have h1 := equidecomposable_of_expandsInto hPc hQc (lt_min (by norm_num) (one_div_pos.2 hM))
    (lt_min (by norm_num) (one_div_pos.2 hM')) hu hu'
  have h2 : Fintype.card (Fin M × Fin 4) + Fintype.card (Fin M' × Fin 4) = 4 * (M + M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rwa [h2] at h1

end Paper4
