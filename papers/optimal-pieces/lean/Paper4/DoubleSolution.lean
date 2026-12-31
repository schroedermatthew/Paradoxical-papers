import Paper4.Combine
import Paper4.Solutions

/-!
# Paper 4: from a list of rational motions to upper bounds (Sections 4.2 and 6.4)

A list of `N` rational motions that works for the rational ball with clopen pieces and for the real ball with arbitrary pieces
gives the upper bound `N` in both cases of Theorem 1.
-/

namespace Paper4

open Set Topology Metric

section Groups

variable {Γ Γ' Z ι J : Type*} [Group Γ] [Group Γ'] [MulAction Γ Z] [MulAction Γ' Z]

/-- A partition depends only on the maps. -/
theorem IsSolution.congr_smul {B : Set Z} {row : ι → J} {s : ι → Γ} {s' : ι → Γ'} {P : ι → Set Z}
    (h : IsSolution B row s P) (hs : ∀ i (x : Z), s' i • x = s i • x) : IsSolution B row s' P := by
  have h1 := h.map (f := id) (s := s') Function.injective_id fun i x => (hs i x).symm
  simpa using h1

/-- More motions do not make the minimum larger. -/
theorem minPieces_le_of_subgroup {H : Subgroup Γ} {B : Set Z} {good : Set Z → Prop} {m : ℕ} :
    minPieces Γ B good m ≤ minPieces H B good m := by
  refine le_minPieces fun n hn => minPieces_le ?_
  obtain ⟨row, s, P, h, hP⟩ := hn
  exact ⟨row, fun i => (s i).1, P, h.congr_smul fun _ _ => rfl, hP⟩

theorem minPieces_mono_group {H H' : Subgroup Γ} (hH : H ≤ H') {B : Set Z} {good : Set Z → Prop} {m : ℕ} :
    minPieces H' B good m ≤ minPieces H B good m := by
  refine le_minPieces fun n hn => minPieces_le ?_
  obtain ⟨row, s, P, h, hP⟩ := hn
  exact ⟨row, fun i => ⟨(s i).1, hH (s i).2⟩, P, h.congr_smul fun _ _ => rfl, hP⟩

end Groups

/-- A list of `N` rational motions that makes `m` copies of the rational ball of radius `r` with clopen pieces, and `m`
copies of the open and of the closed real ball with arbitrary pieces. -/
def DoubleSolution (n m N : ℕ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (row : ι → Fin m) (s : ι → ratMotions n), Nat.card ι = N ∧
    (∃ P : ι → Set (ratPoints (Fin n)),
      IsSolution {x : ratPoints (Fin n) | ‖(x : EuclideanSpace ℝ (Fin n))‖ < r} row s P ∧ ∀ i, IsClopen (P i)) ∧
    ∀ U : Set (EuclideanSpace ℝ (Fin n)), U = ball 0 r ∨ U = closedBall 0 r →
      ∃ P : ι → Set (EuclideanSpace ℝ (Fin n)), IsSolution U row s P

variable {n m N : ℕ} {r : ℝ}

/-- **The upper bound for the rational ball.** -/
theorem DoubleSolution.rational (h : DoubleSolution n m N r) :
    minPieces (ratMotions n) (ratBall n r) (fun C => IsClopen ((↑) ⁻¹' C : Set (ratBall n r))) m ≤ N := by
  obtain ⟨ι, hι, row, s, hN, ⟨P, hP, hc⟩, _⟩ := h
  have h1 := hP.map (f := ((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n))) (s := s) Subtype.val_injective
    fun _ _ => rfl
  have h2 : ((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n)) ''
      {x : ratPoints (Fin n) | ‖(x : EuclideanSpace ℝ (Fin n))‖ < r} = ratBall n r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
  rw [h2] at h1
  rw [← hN]
  refine h1.minPieces_le fun i => ?_
  let f : ratBall n r → ratPoints (Fin n) := fun x => ⟨x.1, x.2.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have h3 : ((↑) ⁻¹' (((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n)) '' P i) : Set (ratBall n r)) =
      f ⁻¹' P i := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      have h4 : f x = y := Subtype.ext e.symm
      rw [mem_preimage, h4]
      exact hy
    · intro hx
      exact ⟨f x, hx, rfl⟩
  rw [h3]
  exact (hc i).preimage hf

theorem image_ball_similar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) : (fun x => c + (a / r) • x) '' ball 0 r = ball c a ∧
      (fun x => c + (a / r) • x) '' closedBall 0 r = closedBall c a := by
  have h1 : 0 < a / r := div_pos ha hr
  have h2 : ∀ x : E, ‖c + (a / r) • x - c‖ = a / r * ‖x‖ := fun x => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1.le]
  have h3 : ∀ y : E, c + (a / r) • ((r / a) • (y - c)) = y := fun y => by
    rw [smul_smul, div_mul_div_cancel₀ hr.ne', div_self ha.ne', one_smul]
    abel
  have h4 : ∀ y : E, ‖(r / a) • (y - c)‖ = r / a * ‖y - c‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr ha).le]
  constructor
  · ext y
    rw [mem_ball_iff_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h2]
      rw [mem_ball_zero_iff] at hx
      calc a / r * ‖x‖ < a / r * r := mul_lt_mul_of_pos_left hx h1
        _ = a := div_mul_cancel₀ _ hr.ne'
    · intro hy
      refine ⟨(r / a) • (y - c), ?_, h3 y⟩
      rw [mem_ball_zero_iff, h4]
      calc r / a * ‖y - c‖ < r / a * a := mul_lt_mul_of_pos_left hy (div_pos hr ha)
        _ = r := div_mul_cancel₀ _ ha.ne'
  · ext y
    rw [mem_closedBall_iff_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h2]
      rw [mem_closedBall_zero_iff] at hx
      calc a / r * ‖x‖ ≤ a / r * r := mul_le_mul_of_nonneg_left hx h1.le
        _ = a := div_mul_cancel₀ _ hr.ne'
    · intro hy
      refine ⟨(r / a) • (y - c), ?_, h3 y⟩
      rw [mem_closedBall_zero_iff, h4]
      calc r / a * ‖y - c‖ ≤ r / a * a := mul_le_mul_of_nonneg_left hy (div_pos hr ha).le
        _ = r := div_mul_cancel₀ _ ha.ne'

/-- **The upper bound for real balls** of any center and any radius, open or closed. -/
theorem DoubleSolution.real (h : DoubleSolution n m N r) (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : B = ball c a ∨ B = closedBall c a) :
    minPieces (directMotions (EuclideanSpace ℝ (Fin n))) B BaireMeasurableSet m ≤ N := by
  obtain ⟨ι, hι, row, s, hN, ⟨P, hP, hc⟩, hreal⟩ := h
  have key : ∀ U : Set (EuclideanSpace ℝ (Fin n)), U = ball 0 r ∨ U = closedBall 0 r → ball 0 r ⊆ U →
      U ⊆ closedBall 0 r → minPieces (directMotions (EuclideanSpace ℝ (Fin n)))
        ((fun x => c + (a / r) • x) '' U) BaireMeasurableSet m ≤ N := by
    intro U hU h1 h2
    obtain ⟨P', hP'⟩ := hreal U hU
    obtain ⟨Q, hQ, hQb⟩ := combine hr h1 h2 hP (fun i => (hc i).isOpen) hP'
    have hQ' : IsSolution U row (fun i => (⟨(s i).1, (s i).2.1⟩ : directMotions (EuclideanSpace ℝ (Fin n)))) Q :=
      hQ.congr_smul fun _ _ => rfl
    obtain ⟨s', Q', hs', hQ'b⟩ := hQ'.similar c (div_pos ha hr) hQb
    rw [← hN]
    exact hs'.minPieces_le hQ'b
  obtain ⟨e1, e2⟩ := image_ball_similar c ha hr
  rcases hB with rfl | rfl
  · rw [← e1]
    exact key _ (Or.inl rfl) subset_rfl ball_subset_closedBall
  · rw [← e2]
    exact key _ (Or.inr rfl) ball_subset_closedBall subset_rfl

/-- There are radii such that no rational point lies on the sphere. -/
theorem exists_radius (n : ℕ) : ∃ r > 0, ∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r := by
  obtain ⟨r, hr, _, h⟩ := exists_irrational_sq one_pos
  refine ⟨r, hr, fun x hx e => ?_⟩
  obtain ⟨q, hq⟩ := ratPoints_norm_sq hx
  rw [e] at hq
  exact h ⟨q, hq.symm⟩

theorem card_label (k : ℕ) (j₀ : Fin k) : Nat.card (Label (Fin k) j₀) = 4 * k + 2 := by
  have h1 : Fintype.card {j : Fin k // j ≠ j₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, h1, Fintype.card_fin,
    Fintype.card_fin]
  have h2 : 0 < k := j₀.pos
  omega

/-- **The construction with `4 m - 2` pieces**, for one radius. -/
theorem RotationData.Good.doubleSolution {S : RotationData (EuclideanSpace ℝ (Fin n))} (hS : S.Good) (hQ : S.Rational)
    (hr : 0 < r) (hsph : ∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r) (hm : 2 ≤ m) : DoubleSolution n m (4 * m - 2) r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  obtain ⟨s, ⟨P, hP, hc⟩, hreal⟩ := hS.exists_solutions hQ hr hsph j₀
  have hinv : ∀ (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
      ‖g x‖ = ‖x‖ := fun g x => g.norm_map x
  refine ⟨Label (Fin k) j₀, inferInstance, fun i => (finSuccEquiv k).symm (labelRow j₀ i), s, ?_,
    ⟨P, hP.reindex (Equiv.refl _) (finSuccEquiv k).symm, hc⟩, fun U hU => ?_⟩
  · rw [card_label]
    omega
  · have h1 : ball 0 r ⊆ U ∧ U ⊆ closedBall 0 r ∧
        ∀ g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x ∈ U, g x ∈ U := by
      rcases hU with rfl | rfl
      · refine ⟨subset_rfl, ball_subset_closedBall, fun g x hx => ?_⟩
        rw [mem_ball_zero_iff, hinv]
        exact mem_ball_zero_iff.1 hx
      · refine ⟨ball_subset_closedBall, subset_rfl, fun g x hx => ?_⟩
        rw [mem_closedBall_zero_iff, hinv]
        exact mem_closedBall_zero_iff.1 hx
    obtain ⟨P', hP'⟩ := hreal U h1.1 h1.2.1 h1.2.2
    exact ⟨P', hP'.reindex (Equiv.refl _) (finSuccEquiv k).symm⟩

end Paper4
