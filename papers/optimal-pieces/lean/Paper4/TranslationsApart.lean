import Paper4.SpanOfShifts
import Paper4.ThreeRows
import Paper4.Wedge

/-!
# Paper 4: how far apart the translations must point (Section 9.9)

Every solution with `4 m - 3` pieces in dimension four has exactly three rows with three pieces, one of each type. The displacement in
the row of type B and its images under the rotation of this row span a space of dimension at least three. The two displacements in
the row of type C form an angle greater than `3 π / 4`.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric Module InnerProductGeometry
open scoped RealInnerProductSpace

section Angle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι J : Type*} {r : ℝ} {row : ι → J}
  {s : ι → E ≃ᵢ E} {W : ι → Set E}

/-- **The displacements in the row of type C.** -/
theorem OpenRows.angle_gt (h : OpenRows r row s W) (hr : 0 < r) (hE : 2 ≤ finrank ℝ E) {jA jB jC : J} (hAB : jA ≠ jB) (hAC : jA ≠ jC)
    (hBC : jB ≠ jC) {a : Fin 3 → ι} {b₁ b₂ e c p q : ι} (hA : TypeA row s jA a) (hB : TypeB row s jB b₁ b₂ e)
    (hC : TypeC row s jC c p q) : 3 * Real.pi / 4 < angle (s p 0) (s q 0) := by
  by_contra hcon
  push Not at hcon
  borelize E
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- the displacements after the central motion is undone
  have hsymm : ∀ {i i' : ι}, s i 0 = 0 → s i' 0 ≠ 0 → (s i).symm (s i' 0) ≠ 0 := fun {i i'} h0 h1 h2 => h1 (by
    have h3 := congrArg (s i) h2
    rwa [(s i).apply_symm_apply, h0] at h3)
  set u := (s c).symm (s p 0) with hu
  set v := (s c).symm (s q 0) with hv
  have hu0 : u ≠ 0 := hsymm hC.central hC.moved₁
  have hv0 : v ≠ 0 := hsymm hC.central hC.moved₂
  have hang : angle u v ≤ 3 * Real.pi / 4 := by
    have h1 := (orthogonalPart (s c)).toLinearIsometry.angle_map u v
    change angle (orthogonalPart (s c) u) (orthogonalPart (s c) v) = _ at h1
    rw [← apply_of_central hC.central, ← apply_of_central hC.central, hu, hv, (s c).apply_symm_apply, (s c).apply_symm_apply] at h1
    rw [hu, hv, ← h1]
    exact hcon
  -- a thin shell
  obtain ⟨r', hr', hrr, h1, h2, h3⟩ : ∃ r', 0 ≤ r' ∧ r' < r ∧ r ^ 2 - r' ^ 2 ≤ ‖s e 0‖ ^ 2 ∧ r ^ 2 - r' ^ 2 ≤ ‖u‖ ^ 2 ∧
      r ^ 2 - r' ^ 2 ≤ ‖v‖ ^ 2 := by
    have h4 : Continuous fun x : ℝ => r ^ 2 - x ^ 2 := by fun_prop
    have h3 : ∀ w : E, w ≠ 0 → ∀ᶠ x : ℝ in 𝓝 r, r ^ 2 - x ^ 2 < ‖w‖ ^ 2 := fun w hw => by
      refine h4.continuousAt.eventually_lt continuousAt_const ?_
      rw [sub_self]
      exact pow_pos (norm_pos_iff.2 hw) 2
    obtain ⟨x, ⟨⟨⟨h5, h6⟩, h7⟩, hx0⟩, hxr⟩ := ((((((h3 _ hB.moved).and (h3 _ hu0)).and (h3 _ hv0)).and (lt_mem_nhds hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio r))).exists
    exact ⟨x, hx0.le, hxr, h5.le, h6.le, h7.le⟩
  set S := shell E r' r with hS
  have hSo : IsOpen S := isOpen_shell _ _
  have hinv : ∀ i, s i 0 = 0 → ∀ x, s i x ∈ S ↔ x ∈ S := fun i hi x => by
    change (r' < ‖s i x‖ ∧ ‖s i x‖ < r) ↔ _
    rw [norm_of_central hi]
    exact Iff.rfl
  let X : Set E := S ∩ (missed u r ∩ missed v r)
  let D₀ : Set E := s b₁ ⁻¹' (missed (s e 0) r ∩ S)
  have hXo : IsOpen X := hSo.inter ((isOpen_missed _ _).inter (isOpen_missed _ _))
  have hD₀o : IsOpen D₀ := ((isOpen_missed _ _).inter hSo).preimage (s b₁).continuous
  have hXt : Thin X := by
    have t1 : ∀ w ρ, Thin (closedBall w ρ : Set E) := fun w ρ =>
      measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume w ρ)
    have t2 : Thin (ball 0 r : Set E) := measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume 0 r)
    have t3 : ∀ w : E, missed w r = (closedBall w r)ᶜ := fun w => by
      ext y
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      exact Iff.rfl
    have t4 : S = (closedBall 0 r')ᶜ ∩ ball 0 r := by
      ext y
      rw [mem_inter_iff, mem_compl_iff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_le]
      exact Iff.rfl
    change Thin (S ∩ (missed u r ∩ missed v r))
    rw [t3, t3, t4]
    exact ((t1 _ _).compl.inter t2).inter ((t1 _ _).compl.inter (t1 _ _).compl)
  -- the inequality for the three rows
  let V : Option (Fin 3) → Set E := fun t => W (t.elim c a)
  have hlab : ∀ t t' : Option (Fin 3), t ≠ t' → t.elim c a ≠ t'.elim c a := by
    rintro (_ | k) (_ | k') hne h4
    · exact hne rfl
    · exact hAC ((hA.mem k').symm.trans ((congrArg row h4).symm.trans hC.mem))
    · exact hAC ((hA.mem k).symm.trans ((congrArg row h4).trans hC.mem))
    · exact hne (congrArg some (hA.inj h4))
  have hrowB : ∀ b, row (cond b b₁ b₂) = jB := by
    rintro (_ | _)
    exacts [hB.mem₂, hB.mem₁]
  have h4 := volume_three_rows (a := fun k => s (a k)) (X := X) (S := S) (D₀ := D₀) (V := V) (B := fun b => W (cond b b₁ b₂))
    (g := (s b₁).trans (s b₂).symm) hSo (volume_shell_ne_top r' r) (fun k => hinv _ (hA.central k)) hXo (fun x hx => hx.1) hXt
    (fun t => h.isOpen _) (fun t t' ht => h.disjoint _ _ (hlab t t' ht))
    (h.dense_typeC hC hXo (fun x hx => hx.1.2) (fun x hx => hx.2.1) fun x hx => hx.2.2) (fun K N hN hNS hex => by
      have h5 := h.allowed (j := jA) (a '' K) hN (hNS.trans (shell_subset_ball _ _)) fun i hi hiK => by
        obtain ⟨k, rfl⟩ := hA.all i hi
        exact hex k fun hk => hiK (mem_image_of_mem _ hk)
      rwa [biUnion_image] at h5) hD₀o (fun x hx => (hinv _ hB.central₁ x).1 hx.2) (fun x => by
      change (s b₂).symm (s b₁ x) ∈ S ↔ _
      rw [← hinv b₂ hB.central₂, (s b₂).apply_symm_apply, hinv b₁ hB.central₁]) (fun b => h.isOpen _) (h.disjoint _ _ hB.ne)
    (fun b t => h.disjoint _ _ fun h5 => by
      have h6 := (hrowB b).symm.trans (congrArg row h5)
      rcases t with _ | k
      · exact hBC (h6.trans hC.mem)
      · exact hAB ((h6.trans (hA.mem k)).symm))
    (h.dense_typeB hB hD₀o (fun x hx => ((hinv _ hB.central₁ x).1 hx.2).2) fun x hx => by
      rw [← norm_apply_sub]
      exact hx.1)
  -- the volumes
  have h5 : volume D₀ = volume (missed (s e 0) r ∩ S) :=
    (measurePreserving_isometry _).measure_preimage ((isOpen_missed _ _).inter hSo).measurableSet.nullMeasurableSet
  have h6 : volume S < 2 * volume D₀ := by
    rw [h5]
    exact volume_shell_lt hE hr' hrr hB.moved h1
  have h7 : volume S ≤ 8 * volume X := by
    have w1 : ENNReal.ofReal ((Real.pi - angle u v) / (2 * Real.pi)) * volume S ≤ volume X := by
      refine (volume_wedge hE hSo.measurableSet (volume_shell_ne_top r' r) (fun x y hxy hx => ?_) hu0 hv0).trans (measure_mono ?_)
      · change r' < ‖y‖ ∧ ‖y‖ < r
        rw [← hxy]
        exact hx
      · rintro y ⟨hy, hyu, hyv⟩
        have h8 : ∀ w : E, ⟪y, w⟫ ≤ 0 → r ^ 2 - r' ^ 2 ≤ ‖w‖ ^ 2 → r < ‖y - w‖ := fun w hw hw' => by
          refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
          rw [norm_sub_sq_real]
          have h9 : r' ^ 2 < ‖y‖ ^ 2 := pow_lt_pow_left₀ hy.1 hr' two_ne_zero
          linarith
        exact ⟨hy, h8 u hyu h2, h8 v hyv h3⟩
    have w2 : (1 / 8 : ℝ) ≤ (Real.pi - angle u v) / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]
      linarith
    have w3 : (8 : ENNReal) * ENNReal.ofReal (1 / 8) = 1 := by
      rw [show (8 : ENNReal) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc volume S = 8 * (ENNReal.ofReal (1 / 8) * volume S) := by rw [← mul_assoc, w3, one_mul]
      _ ≤ 8 * volume X := by
        gcongr
        refine le_trans ?_ w1
        gcongr
  have h8 : 2 * volume S < 2 * volume S := by
    calc 2 * volume S = volume S + volume S := two_mul _
      _ < 2 * volume D₀ + 8 * volume X := ENNReal.add_lt_add_of_lt_of_le (volume_shell_ne_top r' r) h6 h7
      _ = 2 * (volume D₀ + 4 * volume X) := by
        rw [mul_add, ← mul_assoc]
        norm_num
      _ ≤ 2 * volume S := mul_le_mul_right h4 2
  exact lt_irrefl _ h8

end Angle

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- **How far apart the translations must point** (Section 9.9). Let `m ≥ 3`, and let a ball of radius `r` about zero in dimension four
be cut into `4 m - 3` pieces with the property of Baire that make `m` copies, or let the rational ball be cut into `4 m - 3` clopen
pieces that make `m` copies. Then exactly three rows have three pieces, one of each type. In the row of type B let `R` be the quotient
of the two central motions and `w` the displacement of the third motion. The vectors `R ^ i w` span a space of dimension at least
three. In the row of type C the two displacements form an angle greater than `3 π / 4`. -/
theorem translations_apart {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 0 < r) {ι : Type*} [Finite ι] {row : ι → Fin m} {s : ι → 𝔽 ≃ᵢ 𝔽}
    {P : ι → Set 𝔽} {B : Set 𝔽} (hP : IsSolution B row s P) (hcard : Nat.card ι = 4 * m - 3)
    (hB : (ball 0 r ⊆ B ∧ B ⊆ closedBall 0 r ∧ ∀ i, BaireMeasurableSet (P i)) ∨
      (B = ratBall 4 r ∧ ∀ i, IsClopen ((↑) ⁻¹' P i : Set (ratBall 4 r)))) :
    ∃ (jA jB jC : Fin m) (a : Fin 3 → ι) (b₁ b₂ e c p q : ι), TypeA row s jA a ∧ TypeB row s jB b₁ b₂ e ∧ TypeC row s jC c p q ∧
      jA ≠ jB ∧ jA ≠ jC ∧ jB ≠ jC ∧ (∀ j, pieces row j = 3 ↔ j = jA ∨ j = jB ∨ j = jC) ∧
      3 ≤ finrank ℝ (orbitSpan ((orthogonalPart (s b₁))⁻¹ * orthogonalPart (s b₂)) ((s b₁).symm (s e 0))) ∧
      3 * Real.pi / 4 < angle (s p 0) (s q 0) := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨h0, W, hW⟩ : (0 : 𝔽) ∈ B ∧ ∃ W : ι → Set 𝔽, OpenRows r row s W := by
    rcases hB with ⟨h1, h2, h3⟩ | ⟨rfl, h1⟩
    · exact ⟨h1 (mem_ball_self hr), exists_openRows_of_baire hr h1 h2 hP h3⟩
    · refine ⟨⟨fun i => ⟨0, by simp⟩, by simpa using hr⟩, exists_openRows_of_dense hr
        (fun x (hx : x ∈ ratBall 4 r) => mem_ball_zero_iff.2 hx.2) (ball_subset_closure_ratBall 4 r) hP fun i => ?_⟩
      obtain ⟨O, hO, h2⟩ := isOpen_induced_iff.1 (h1 i).isOpen
      refine ⟨O, hO, ?_⟩
      ext x
      constructor
      · rintro ⟨hx, hxB⟩
        exact (Set.ext_iff.1 h2 ⟨x, hxB⟩).1 hx
      · intro hx
        exact ⟨(Set.ext_iff.1 h2 ⟨x, hP.subset i hx⟩).2 hx, hP.subset i hx⟩
  have hE : finrank ℝ 𝔽 = 4 := finrank_euclideanSpace_fin
  obtain ⟨jA, jB, jC, a, b₁, b₂, e, c, p, q, tA, tB, tC, hAB, hAC, hBC, hall⟩ := hW.exists_types hr hE.ge (hP.central_row_unique h0) (by
    rw [Fintype.card_fin]
    omega)
  refine ⟨jA, jB, jC, a, b₁, b₂, e, c, p, q, tA, tB, tC, hAB, hAC, hBC, fun j => ⟨hall j, ?_⟩, ?_, hW.angle_gt hr (by omega) hAB hAC hBC tA tB tC⟩
  · -- each row has at least three pieces
    have h3 : ∀ {j : Fin m} {x y z : ι}, (∀ i, row i = j → i = x ∨ i = y ∨ i = z) → pieces row j ≤ 3 := by
      intro j x y z h
      refine (ncard_le_ncard (t := {x, y, z}) (fun i hi => ?_) (toFinite _)).trans ?_
      · rcases h i hi with rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · refine (ncard_insert_le _ _).trans ?_
        have h4 := ncard_insert_le y {z}
        rw [ncard_singleton] at h4
        omega
    borelize 𝔽
    have h4 := (hW.short_rows hr (by omega) (hP.central_row_unique h0)).1
    rintro (rfl | rfl | rfl)
    · refine le_antisymm (h3 (x := a 0) (y := a 1) (z := a 2) fun i hi => ?_) (h4 _)
      obtain ⟨k, rfl⟩ := tA.all i hi
      fin_cases k
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · exact le_antisymm (h3 tB.all) (h4 _)
    · exact le_antisymm (h3 tC.all) (h4 _)
  · have h5 := hW.orbitSpan_ge hr hBC tB tC
    rw [hE] at h5
    omega

end Paper4
