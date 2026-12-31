import Paper4.OccupiedVolume

/-!
# Paper 4: the inequality for three rows (Section 9.9)
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {a : Fin 3 → E ≃ᵢ E} {X S D₀ : Set E} {V : Option (Fin 3) → Set E} {B : Bool → Set E} {g : E ≃ᵢ E}

/-- The two labels that are left if `k` is excluded. -/
def leftLabel (k : Fin 3) (b : Bool) : Fin 3 := cond b (k + 1) (k + 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem excluded_subset (ha : ∀ k x, a k x ∈ S ↔ x ∈ S) (hXS : X ⊆ S) (j : ℕ) (k : Fin 3) : excluded a X j k ⊆ S := by
  rintro y ⟨t, -, hy⟩
  have h1 := (ha k _).2 (occupied_subset ha hXS j t hy)
  rwa [(a k).apply_symm_apply] at h1

/-- Lemma 2 for the targets of row B with two labels, for the points of `X`, and for the targets of row A with one excluded label. -/
theorem volume_step (hS : IsOpen S) (hfin : volume S ≠ ⊤) (ha : ∀ k x, a k x ∈ S ↔ x ∈ S) (hX : IsOpen X) (hXS : X ⊆ S)
    (hV : ∀ t, IsOpen (V t)) (hVd : ∀ t t', t ≠ t' → Disjoint (V t) (V t')) (hXV : X ⊆ closure (V none))
    (hrow : ∀ (K : Set (Fin 3)) (N : Set E), IsOpen N → N ⊆ S → (∀ i ∉ K, Disjoint N (a i '' V (some i))) →
      N ⊆ closure (⋃ i ∈ K, a i '' V (some i))) (hD₀ : IsOpen D₀) (hDS : D₀ ⊆ S) (hg : ∀ x, g x ∈ S ↔ x ∈ S) (hB : ∀ t, IsOpen (B t))
    (hBd : Disjoint (B true) (B false)) (hBV : ∀ t t', Disjoint (B t) (V t')) (hD₀c : D₀ ⊆ closure (B true ∪ g ⁻¹' B false)) (j : ℕ) :
    volume D₀ + volume X + (volume (oneLeft a X j 0) + volume (oneLeft a X j 1) + volume (oneLeft a X j 2)) ≤ volume S := by
  have hocc := occupied_subset_closure ha hX hXS hV hVd hXV hrow j
  have hL := isOpen_oneLeft (a := a) hX j
  have hLS : ∀ k, oneLeft a X j k ⊆ S := fun k => sdiff_subset.trans (excluded_subset ha hXS j k)
  let c : Bool ⊕ Fin 3 → E ≃ᵢ E := Sum.elim (fun t => cond t g (IsometryEquiv.refl E)) fun k => (a (k + 1)).trans (a (k + 2)).symm
  let D : Bool ⊕ Fin 3 → Set E := Sum.elim (fun t => cond t D₀ X) fun k => a (k + 1) ⁻¹' oneLeft a X j k
  let M : (Bool ⊕ Fin 3) × Bool → Set E := fun p => Sum.elim (fun t => cond t (B p.2) (cond p.2 (V none) ∅))
    (fun k => V (some (leftLabel k p.2)) ∩ a (leftLabel k p.2) ⁻¹' oneLeft a X j k) p.1
  have hlab : ∀ (k k' : Fin 3) (b b' : Bool), leftLabel k b = leftLabel k' b' → (k, b) ≠ (k', b') → k ≠ k' := by decide
  have h1 := volume_le_of_open_marks hS hfin (c := c) (D := D) (M := M) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_three] at h1
    have h2 : ∀ k : Fin 3, volume (D (Sum.inr k)) = volume (oneLeft a X j k) := fun k =>
      (measurePreserving_isometry (a (k + 1))).measure_preimage (hL k).measurableSet.nullMeasurableSet
    rw [h2, h2, h2] at h1
    exact h1
  · rintro ((_ | _) | k) x
    · exact Iff.rfl
    · exact hg x
    · change (a (k + 2)).symm (a (k + 1) x) ∈ S ↔ _
      rw [← ha (k + 2), (a (k + 2)).apply_symm_apply, ha]
  · rintro ((_ | _) | k)
    · exact hX
    · exact hD₀
    · exact (hL k).preimage (a (k + 1)).continuous
  · rintro ((_ | _) | k)
    · exact hXS
    · exact hDS
    · exact fun x hx => (ha (k + 1) x).1 (hLS k hx)
  · rintro ⟨(_ | _) | k, b⟩
    · cases b
      · exact isOpen_empty
      · exact hV none
    · exact hB b
    · exact (hV _).inter ((hL k).preimage (a _).continuous)
  · have hNone : ∀ b : Bool, (cond b (V none) ∅ : Set E) ⊆ V none := by
      rintro (_ | _)
      exacts [empty_subset _, subset_rfl]
    rintro ⟨(_ | _) | k, b⟩ ⟨(_ | _) | k', b'⟩ hne
    · cases b <;> cases b'
      · exact absurd rfl hne
      · exact empty_disjoint _
      · exact disjoint_empty _
      · exact absurd rfl hne
    · exact ((hBV b' none).mono_right (hNone b)).symm
    · exact (hVd none _ (by simp)).mono (hNone b) inter_subset_left
    · exact (hBV b none).mono_right (hNone b')
    · cases b <;> cases b'
      · exact absurd rfl hne
      · exact hBd.symm
      · exact hBd
      · exact absurd rfl hne
    · exact (hBV b _).mono_right inter_subset_left
    · exact ((hVd none _ (by simp)).mono (hNone b') inter_subset_left).symm
    · exact ((hBV b' _).mono_right inter_subset_left).symm
    · by_cases hl : leftLabel k b = leftLabel k' b'
      · have hk := hlab k k' b b' hl fun h => hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
        rw [disjoint_left]
        rintro z ⟨-, hz⟩ ⟨-, hz'⟩
        replace hz : a (leftLabel k b) z ∈ oneLeft a X j k := hz
        replace hz' : a (leftLabel k' b') z ∈ oneLeft a X j k' := hz'
        rw [hl] at hz
        exact (oneLeft_disjoint j hk).le_bot ⟨hz, hz'⟩
      · exact (hVd _ _ fun h => hl (Option.some.inj h)).mono inter_subset_left inter_subset_left
  · rintro ((_ | _) | k)
    · exact hXV.trans (closure_mono subset_union_left)
    · exact hD₀c
    · -- only two labels are left
      intro z hz
      change a (k + 1) z ∈ oneLeft a X j k at hz
      have h2 := hrow {k + 1, k + 2} (oneLeft a X j k) (hL k) (hLS k) (fun i hi => by
        have h3 : ∀ k i : Fin 3, i ≠ k + 1 → i ≠ k + 2 → i = k := by decide
        obtain rfl := h3 k i (fun h => hi (Or.inl h)) fun h => hi (Or.inr h)
        exact (excluded_disjoint hV hVd hocc i).mono_left sdiff_subset) hz
      have h3 : a (k + 1) z ∈ closure (oneLeft a X j k ∩ ⋃ i ∈ ({k + 1, k + 2} : Set (Fin 3)), a i '' V (some i)) :=
        (hL k).inter_closure ⟨hz, h2⟩
      have h4 : z ∈ (a (k + 1)).toHomeomorph ⁻¹' closure (oneLeft a X j k ∩ ⋃ i ∈ ({k + 1, k + 2} : Set (Fin 3)), a i '' V (some i)) := h3
      rw [(a (k + 1)).toHomeomorph.preimage_closure] at h4
      refine closure_mono ?_ h4
      rintro x ⟨hx, hx'⟩
      change a (k + 1) x ∈ oneLeft a X j k at hx
      obtain ⟨i, hi, y, hy, hyx⟩ := mem_iUnion₂.1 hx'
      change a i y = a (k + 1) x at hyx
      rcases hi with hi | hi
      · left
        have hi' : i = k + 1 := hi
        subst hi'
        rw [(a (k + 1)).injective hyx] at hy
        exact ⟨hy, hx⟩
      · right
        have hi' : i = k + 2 := hi
        subst hi'
        have h5 : (a (k + 2)).symm (a (k + 1) x) = y := by rw [← hyx, (a (k + 2)).symm_apply_apply]
        change (a (k + 2)).symm (a (k + 1) x) ∈ V (some (k + 2)) ∩ a (k + 2) ⁻¹' oneLeft a X j k
        rw [h5]
        refine ⟨hy, ?_⟩
        change a (k + 2) y ∈ oneLeft a X j k
        rw [hyx]
        exact hx

/-- **The inequality for the three rows.** Here `X` is the set of points that are needed in row C, and `D₀` the set of targets in row B
with two labels. -/
theorem volume_three_rows (hS : IsOpen S) (hfin : volume S ≠ ⊤) (ha : ∀ k x, a k x ∈ S ↔ x ∈ S) (hX : IsOpen X) (hXS : X ⊆ S)
    (hXt : Thin X) (hV : ∀ t, IsOpen (V t)) (hVd : ∀ t t', t ≠ t' → Disjoint (V t) (V t')) (hXV : X ⊆ closure (V none))
    (hrow : ∀ (K : Set (Fin 3)) (N : Set E), IsOpen N → N ⊆ S → (∀ i ∉ K, Disjoint N (a i '' V (some i))) →
      N ⊆ closure (⋃ i ∈ K, a i '' V (some i))) (hD₀ : IsOpen D₀) (hDS : D₀ ⊆ S) (hg : ∀ x, g x ∈ S ↔ x ∈ S) (hB : ∀ t, IsOpen (B t))
    (hBd : Disjoint (B true) (B false)) (hBV : ∀ t t', Disjoint (B t) (V t')) (hD₀c : D₀ ⊆ closure (B true ∪ g ⁻¹' B false)) :
    volume D₀ + 4 * volume X ≤ volume S := by
  have hle : ∀ {A : Set E}, A ⊆ S → volume A = ((volume A).toNNReal : ℝ≥0∞) := fun {A} hA =>
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top hfin (measure_mono hA))).symm
  let o : ℕ → Fin 3 → ℝ≥0 := fun j k => (volume (occupied a X j (some k))).toNNReal
  let l : ℕ → Fin 3 → ℝ≥0 := fun j k => (volume (oneLeft a X j k)).toNNReal
  set x := (volume X).toNNReal with hx
  set d := (volume D₀).toNNReal with hd
  set m := (volume S).toNNReal with hm
  have ho : ∀ j k, volume (occupied a X j (some k)) = o j k := fun j k => hle (occupied_subset ha hXS j _)
  have hl : ∀ j k, volume (oneLeft a X j k) = l j k := fun j k => hle (sdiff_subset.trans (excluded_subset ha hXS j k))
  have h1 : ∀ j, (d : ℝ) + x + (l j 0 + l j 1 + l j 2) ≤ m := fun j => by
    have h2 := volume_step hS hfin ha hX hXS hV hVd hXV hrow hD₀ hDS hg hB hBd hBV hD₀c j
    rw [hl, hl, hl, hle hDS, hle hXS, hle subset_rfl] at h2
    exact_mod_cast h2
  have h2 : ∀ j k, (x : ℝ) + (o j (k + 1) + o j (k + 2)) ≤ l j k + (o (j + 1) (k + 1) + o (j + 1) (k + 2)) := fun j k => by
    have h3 := volume_oneLeft hX hXt hV hVd j (occupied_subset_closure ha hX hXS hV hVd hXV hrow j) k
    rw [ho, ho, ho, ho, hl, hle hXS] at h3
    exact_mod_cast h3
  have h3 : ∀ j, (d : ℝ) + 4 * x - m ≤ 2 * ((o (j + 1) 0 + o (j + 1) 1 + o (j + 1) 2) - (o j 0 + o j 1 + o j 2)) := fun j => by
    have e0 : (x : ℝ) + (o j 1 + o j 2) ≤ l j 0 + (o (j + 1) 1 + o (j + 1) 2) := h2 j 0
    have e1 : (x : ℝ) + (o j 2 + o j 0) ≤ l j 1 + (o (j + 1) 2 + o (j + 1) 0) := h2 j 1
    have e2 : (x : ℝ) + (o j 0 + o j 1) ≤ l j 2 + (o (j + 1) 0 + o (j + 1) 1) := h2 j 2
    have e3 := h1 j
    linarith
  -- the occupied sources are disjoint, so their volumes together are bounded
  have h4 : ∀ n : ℕ, (n : ℝ) * ((d : ℝ) + 4 * x - m) ≤ 2 * (o n 0 + o n 1 + o n 2) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      positivity
    | succ n ih =>
      have := h3 n
      push_cast
      linarith
  have h5 : ∀ n, (o n 0 + o n 1 + o n 2 : ℝ) ≤ m := fun n => by
    have hd : ∀ {k k' : Fin 3}, k ≠ k' → Disjoint (occupied a X n (some k)) (occupied a X n (some k')) := fun hk =>
      occupied_disjoint hX hV hVd (occupied_subset_closure ha hX hXS hV hVd hXV hrow n) fun h => hk (Option.some.inj h)
    have hopen := isOpen_occupied (a := a) hX n
    have h7 : volume (occupied a X n (some 0)) + volume (occupied a X n (some 1)) + volume (occupied a X n (some 2)) ≤ volume S := by
      rw [← measure_union (hd (by decide)) (hopen _).measurableSet,
        ← measure_union (disjoint_union_left.2 ⟨hd (by decide), hd (by decide)⟩) (hopen _).measurableSet]
      exact measure_mono (union_subset (union_subset (occupied_subset ha hXS n _) (occupied_subset ha hXS n _)) (occupied_subset ha hXS n _))
    rw [ho, ho, ho, hle subset_rfl] at h7
    exact_mod_cast h7
  have h6 : (d : ℝ) + 4 * x ≤ m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (m : ℝ) / ((d : ℝ) + 4 * x - m))
    rw [div_lt_iff₀ (by linarith)] at hn
    have := h4 n
    have := h5 n
    linarith
  rw [hle hDS, hle hXS, hle subset_rfl]
  exact_mod_cast h6

end Paper4
