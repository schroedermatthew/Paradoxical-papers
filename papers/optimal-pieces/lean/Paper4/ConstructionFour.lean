import Paper4.LettersFour
import Paper4.Fill

/-!
# Paper 4: `4 m - 3` pieces in dimension four (Theorem 1 for `n = 4`, Section 9.8)

Lemma 9 matches everything outside of the holes. The balls around the centers fill the holes in the targets. There are
three pieces in each row, and one more piece in all but one of the rows of type A.
-/

namespace Paper4

open Topology Metric

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

theorem isBall_of {r : ℝ} {S : Set 𝔽} (hS : S = ball 0 r ∨ S = closedBall 0 r) : IsBall S r := by
  refine ⟨(ball_cases hS).1, fun x hx => ?_, fun x y hxy hx => ?_⟩
  · by_contra h
    exact absurd hx (not_lt.2 ((ball_cases hS).2 x h))
  · rcases hS with rfl | rfl
    · rw [mem_ball_zero_iff] at hx ⊢
      rwa [← hxy]
    · rw [mem_closedBall_zero_iff] at hx ⊢
      rwa [← hxy]

/-- Small translation parts change the norm by little. -/
theorem lmove_norm {a : ℕ} (D : FourData a) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ l, ‖D.shift l‖ ≤ ε) (i : FourLabel a) (x : 𝔽) :
    ‖D.lmove i x‖ ≤ ‖x‖ + ε ∧ ‖(D.lmove i).symm x‖ ≤ ‖x‖ + ε := by
  obtain ⟨j, _ | b⟩ := i
  · have h1 : ‖x‖ ≤ ‖x‖ + ε := by linarith
    exact ⟨h1, h1⟩
  · constructor
    · change ‖D.L (j, b) x + D.shift (j, b)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      linarith [h (j, b)]
    · set y := (D.lmove (j, some b)).symm x with hy
      have h1 : D.L (j, b) y + D.shift (j, b) = x := (D.lmove (j, some b)).apply_symm_apply x
      have h2 : ‖y‖ = ‖x - D.shift (j, b)‖ := by rw [← h1, add_sub_cancel_right, LinearIsometryEquiv.norm_map]
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      linarith [h (j, b)]

section Solution

variable {k : ℕ}

/-- The rows of all motions: three labels in each row, and one more motion in `k` rows of type A. -/
def fullRow : FourLabel (k + 1) ⊕ Fin k → FourRow (k + 1) := Sum.elim Prod.fst fun i => .inl i.succ

/-- The motion that fills the center of a row. -/
def fillLab : FourRow (k + 1) → FourLabel (k + 1) ⊕ Fin k :=
  Sum.elim (Fin.cases (.inl (.inl 0, none)) .inr) fun b => .inl (.inr b, some true)

variable {D : FourData (k + 1)} {x : Fin k → 𝔽} {r ρ : ℝ} {S : Set 𝔽}

/-- **The holes are filled.** -/
theorem filled_solution {Z : Type*} [MulAction (ratMotions 4) Z] {π : Z → 𝔽} (hπ : ∀ (g : ratMotions 4) z, π (g • z) = g.1 (π z))
    (hS : IsBall S r) (hr : 0 < r) (hc : GoodCenters D (centers D x) r) (hH : D.Holes (⋃ j, ball (centers D x j) ρ) (ball 0 ρ) r)
    (hdisj : ∀ j j' y, y ∈ ball (centers D x j) ρ → y ∈ ball (centers D x j') ρ → j = j') {s : FourLabel (k + 1) → ratMotions 4}
    (hs : ∀ i, (s i).1 = D.lmove i) {T : Fin k → ratMotions 4} (hT : ∀ i y, (T i).1 y = y - x i) {P : FourLabel (k + 1) → Set Z}
    (hP : IsRowMatching (π ⁻¹' (S \ ⋃ j, ball (centers D x j) ρ)) (fun _ => π ⁻¹' (S \ ball 0 ρ)) Prod.fst s P) :
    IsSolution (π ⁻¹' S) fullRow (Sum.elim s T) (filled P (fun j => π ⁻¹' ball (centers D x j) ρ) fullRow Sum.inl fillLab) := by
  have h1 : IsRowMatching (π ⁻¹' S \ ⋃ j, π ⁻¹' ball (centers D x j) ρ) (fun _ : FourRow (k + 1) => π ⁻¹' S \ π ⁻¹' ball 0 ρ)
      Prod.fst s P := by
    have h2 : π ⁻¹' (S \ ⋃ j, ball (centers D x j) ρ) = π ⁻¹' S \ ⋃ j, π ⁻¹' ball (centers D x j) ρ := by
      rw [Set.preimage_sdiff, Set.preimage_iUnion]
    rw [← h2]
    exact hP
  have hin : ∀ y ∈ ⋃ j, ball (centers D x j) ρ, y ∈ S := fun y hy => hS.mem y (by linarith [hH.small y hy])
  refine h1.fill (fun i => rfl) (fun i => rfl) ?_ (fun j z hz => hin _ (Set.mem_iUnion.2 ⟨j, hz⟩)) (fun z hz => hin _ (hH.sub hz))
    (fun j j' z hz hz' => hdisj j j' _ hz hz') ?_
  · rintro (i | b)
    · exact Fin.cases rfl (fun i => rfl) i
    · rfl
  · rintro (i | b) z
    · refine Fin.cases ?_ (fun i => ?_) i
      · change π (s (.inl 0, none) • z) ∈ ball 0 ρ ↔ π z ∈ ball (centers D x (.inl 0)) ρ
        rw [hπ, hs, hc.zero]
        rfl
      · change π (T i • z) ∈ ball 0 ρ ↔ π z ∈ ball (x i) ρ
        rw [hπ, hT, mem_ball_zero_iff, mem_ball_iff_norm]
    · change π (s (.inr b, some true) • z) ∈ ball 0 ρ ↔ π z ∈ ball (fillCenter D (.inr b, some true)) ρ
      rw [hπ, hs, mem_ball, mem_ball, ← (D.lmove (.inr b, some true)).dist_eq (π z), fillCenter, IsometryEquiv.apply_symm_apply]

/-- Motions that act as the labels carry the data. -/
theorem carriesFour_of {a : ℕ} {D : FourData a} {Z : Type*} [MulAction (ratMotions 4) Z] {π : Z → 𝔽} (hinj : Function.Injective π)
    (hπ : ∀ (g : ratMotions 4) z, π (g • z) = g.1 (π z)) {s : FourLabel a → ratMotions 4} (hs : ∀ i, (s i).1 = D.lmove i) :
    CarriesFour D π s where
  inj := hinj
  idl j := Subtype.ext (hs (j, none))
  move i x := by rw [hπ, hs]

end Solution

/-- **The solutions with `4 m - 3` pieces.** -/
theorem doubleSolution_four {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 0 < r) (hsph : ∀ x ∈ ratPoints (Fin 4), ‖x‖ ≠ r) :
    DoubleSolution 4 m (4 * m - 3) r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 24 * (Fintype.card (FourLabel (k + 1)) ^ 2 + 1) ^ 147 := ⟨_, rfl⟩
  have hN2 : 24 ≤ N := by
    rw [hN]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨D, -, hD, hspread', hsh, hgood, -⟩ := lemma12 (k + 1) hr (show 1 ≤ 4 * N + 1 by omega)
    ((finite_wordBall (row := (Prod.fst : FourLabel (k + 1) → FourRow (k + 1))) (idl := idLabel) (4 * N)).image toLetters)
  have hspread := hspread' 4 (by omega)
  have hη := lmove_norm D (show 0 ≤ r / 16 by positivity) hsh
  have hedges : ∀ (Y : Finset 𝔽) (K : Finset (𝔽 × FourLetter (k + 1))), (∀ e ∈ K, e.1 ≠ 0 ∧ e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) →
      (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card := fun Y K hK =>
    hspread.edges Y K fun e he => ⟨fun _ => (hK e he).1, (hK e he).2⟩
  obtain ⟨x, hc⟩ := exists_goodCenters hspread le_rfl hD hr hη
  obtain ⟨ρ, hρ, hirr, hH, hdisj⟩ := hc.exists_radius hr
  -- the motions
  let s : FourLabel (k + 1) → ratMotions 4 := fun i => i.2.elim 1 fun b => ⟨D.move (i.1, b), hD _⟩
  have hs : ∀ i, (s i).1 = D.lmove i := by
    rintro ⟨j, _ | b⟩ <;> rfl
  have hT₀ : ∀ i : Fin k, IsometryEquiv.addRight (-x i) ∈ ratMotions 4 := fun i =>
    mem_ratMotions_of_eq (ρ := 1) (v := -x i) (fun y => rfl) detOf_one (fun y hy => hy) (fun y hy => hy) (ratPoints_neg (hc.rat (.inl i.succ)))
  let T : Fin k → ratMotions 4 := fun i => ⟨IsometryEquiv.addRight (-x i), hT₀ i⟩
  have hT : ∀ i y, (T i).1 y = y - x i := fun i y => (sub_eq_add_neg _ _).symm
  have hG : ∀ g ∈ wordBall (Prod.fst : FourLabel (k + 1) → FourRow (k + 1)) idLabel (4 * N), toLetters g ∈
      toLetters '' wordBall (Prod.fst : FourLabel (k + 1) → FourRow (k + 1)) idLabel (4 * N) := fun g hg => Set.mem_image_of_mem _ hg
  have hc1 : CarriesFour D (id : 𝔽 → 𝔽) s := carriesFour_of Function.injective_id (fun _ _ => rfl) hs
  have hc2 : CarriesFour D (Subtype.val : ratPoints (Fin 4) → 𝔽) s := carriesFour_of Subtype.val_injective (fun _ _ => rfl) hs
  let e : FourRow (k + 1) ≃ Fin (k + 3) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool])
  refine ⟨FourLabel (k + 1) ⊕ Fin k, inferInstance, fun i => e (fullRow i), Sum.elim s T, ?_, ?_, fun U hU => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
    omega
  · have hS := isBall_of (r := r) (Or.inl rfl)
    have h5 := (hgood _ (Or.inl rfl)).criterion hc2 hS hr hH (mem_ball_self hρ) hη hN.ge hG hedges
    have h6 : {y : ratPoints (Fin 4) | ‖(y : 𝔽)‖ < r} = Subtype.val ⁻¹' ball (0 : 𝔽) r := by
      ext y
      simp
    have h7 : IsClopen (Subtype.val ⁻¹' ball (0 : 𝔽) r : Set (ratPoints (Fin 4))) := by
      refine ⟨?_, isOpen_ball.preimage continuous_subtype_val⟩
      have h8 : (Subtype.val ⁻¹' ball (0 : 𝔽) r : Set (ratPoints (Fin 4))) = Subtype.val ⁻¹' closedBall (0 : 𝔽) r := by
        ext y
        simp only [Set.mem_preimage, mem_ball_zero_iff, mem_closedBall_zero_iff]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hsph y y.2)⟩
      rw [h8]
      exact isClosed_closedBall.preimage continuous_subtype_val
    have hβ : ∀ c ∈ ratPoints (Fin 4), IsClopen (Subtype.val ⁻¹' ball c ρ : Set (ratPoints (Fin 4))) := fun c hc' => by
      have h9 := isClopen_trace_ball hc' hirr
      have h10 : Subtype.val ⁻¹' ball c ρ = {y : ratPoints (Fin 4) | ‖(y : 𝔽) - c‖ < ρ} := by
        ext y
        rw [Set.mem_preimage, mem_ball_iff_norm]
        rfl
      rwa [h10]
    have hS' : IsClopen (Subtype.val ⁻¹' (ball (0 : 𝔽) r \ ⋃ j, ball (centers D x j) ρ) : Set (ratPoints (Fin 4))) := by
      rw [Set.preimage_sdiff, Set.preimage_iUnion]
      exact h7.diff (isClopen_iUnion_of_finite fun j => hβ _ (hc.rat j))
    have hT' : IsClopen (Subtype.val ⁻¹' (ball (0 : 𝔽) r \ ball 0 ρ) : Set (ratPoints (Fin 4))) := by
      rw [Set.preimage_sdiff]
      exact h7.diff (hβ _ ratPoints_zero)
    obtain ⟨P, hP, hPc⟩ := lemma9_clopen h5 hS' fun _ => hT'
    rw [h6]
    exact ⟨_, (filled_solution (fun _ _ => rfl) hS hr hc hH hdisj hs hT hP).reindex (Equiv.refl _) e,
      isClopen_filled hPc (fun j => hβ _ (hc.rat j)) _ _ _⟩
  · have hS := isBall_of hU
    obtain ⟨P, hP⟩ := lemma9 ((hgood U hU).criterion hc1 hS hr hH (mem_ball_self hρ) hη hN.ge hG hedges)
    exact ⟨_, (filled_solution (π := (id : 𝔽 → 𝔽)) (fun _ _ => rfl) hS hr hc hH hdisj hs hT hP).reindex (Equiv.refl _) e⟩

/-- **Theorem 1 for `n = 4` and `m ≥ 3`.** -/
theorem optimalCounts_four {m : ℕ} (hm : 3 ≤ m) : OptimalCounts 4 m :=
  optimalCounts_of_doubleSolution (by norm_num) (by omega) fun r hr hsph => by
    have h : pieceNumber 4 m = 4 * m - 3 := by
      rw [pieceNumber, if_neg (by norm_num), if_pos rfl]
      omega
    rw [h]
    exact doubleSolution_four hm hr hsph

/-- **Theorem 1.** For all `n ≥ 3` and `m ≥ 2` the least number of pieces is `3 m` for `n = 3`, `max (3 m) (4 m - 3)` for `n = 4` and
`4 m - 2` for `n ≥ 5`. -/
theorem theorem1 {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) : OptimalCounts n m := by
  rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h
  · exact optimalCounts_three hm
  · rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | h
    · exact optimalCounts_two hn
    · exact optimalCounts_four h
  · exact optimalCounts_of_five_le h hm

end Paper4
