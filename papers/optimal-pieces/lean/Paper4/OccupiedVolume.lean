import Paper4.Occupied

/-!
# Paper 4: the volume of the occupied sources (Section 9.9)

For each label `k` let `D k` be the set of targets in row A for which `k` is excluded and the other two labels are not. After many
steps these sets have together almost three times the volume of `X`. For a target in `D k` only two labels are left, so Lemma 2
applies to these targets together with the points of `X` and with the targets of row B that have two labels.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Thin

/-- A set whose boundary has volume zero. -/
def Thin (A : Set E) : Prop := volume (frontier A) = 0

theorem thin_empty : Thin (∅ : Set E) := by
  rw [Thin, frontier_empty, measure_empty]

theorem Thin.compl {A : Set E} (h : Thin A) : Thin Aᶜ := by
  rw [Thin, frontier_compl]
  exact h

theorem thin_iInter {κ : Sort*} [Finite κ] {A : κ → Set E} (h : ∀ k, Thin (A k)) : Thin (⋂ k, A k) := by
  refine measure_mono_null (t := ⋃ k, frontier (A k)) (fun x hx => ?_) (measure_iUnion_null h)
  by_contra hcon
  simp only [mem_iUnion, not_exists] at hcon
  refine hx.2 ?_
  rw [interior_iInter_of_finite, mem_iInter]
  intro k
  by_contra h1
  exact hcon k ⟨closure_mono (iInter_subset _ k) hx.1, h1⟩

theorem thin_iUnion {κ : Sort*} [Finite κ] {A : κ → Set E} (h : ∀ k, Thin (A k)) : Thin (⋃ k, A k) := by
  have h1 := (thin_iInter fun k => (h k).compl).compl
  rwa [← compl_iUnion, compl_compl] at h1

theorem Thin.inter {A B : Set E} (hA : Thin A) (hB : Thin B) : Thin (A ∩ B) := by
  rw [inter_eq_iInter]
  exact thin_iInter fun b => by cases b <;> assumption

theorem Thin.union {A B : Set E} (hA : Thin A) (hB : Thin B) : Thin (A ∪ B) := by
  rw [union_eq_iUnion]
  exact thin_iUnion fun b => by cases b <;> assumption

theorem Thin.preimage {A : Set E} (h : Thin A) (e : E ≃ᵢ E) : Thin (e ⁻¹' A) := by
  have h1 : frontier (e ⁻¹' A) = e ⁻¹' frontier A := (e.toHomeomorph.preimage_frontier A).symm
  rw [Thin, h1, (measurePreserving_isometry e).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet]
  exact h

variable {a : Fin 3 → E ≃ᵢ E} {X : Set E}

theorem thin_excluded {j : ℕ} (h : ∀ t, Thin (occupied a X j t)) (k : Fin 3) : Thin (excluded a X j k) := by
  have h1 : excluded a X j k = ⋃ t : Option (Fin 3), ⋃ _ : t ≠ some k, (a k).symm ⁻¹' occupied a X j t := by
    ext y
    simp [excluded]
  rw [h1]
  exact thin_iUnion fun t => thin_iUnion fun _ => (h t).preimage (a k).symm

theorem thin_occupied (hX : Thin X) (j : ℕ) : ∀ t, Thin (occupied a X j t) := by
  induction j with
  | zero =>
    rintro (_ | i)
    · exact hX
    · exact thin_empty
  | succ j ih =>
    rintro (_ | i)
    · exact hX
    · rw [occupied_succ]
      exact thin_iInter fun k => thin_iInter fun _ => (thin_excluded ih k).preimage (a i)

end Thin

variable {a : Fin 3 → E ≃ᵢ E} {X S : Set E}

/-- The targets for which exactly the label `k` is excluded, up to boundary points. -/
def oneLeft (a : Fin 3 → E ≃ᵢ E) (X : Set E) (j : ℕ) (k : Fin 3) : Set E :=
  excluded a X j k \ closure (excluded a X j (k + 1) ∪ excluded a X j (k + 2))

theorem isOpen_oneLeft (hX : IsOpen X) (j : ℕ) (k : Fin 3) : IsOpen (oneLeft a X j k) :=
  (isOpen_excluded (isOpen_occupied hX j) k).sdiff isClosed_closure

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem oneLeft_disjoint (j : ℕ) {k k' : Fin 3} (hk : k ≠ k') : Disjoint (oneLeft a X j k) (oneLeft a X j k') := by
  have h1 : ∀ k k' : Fin 3, k ≠ k' → k = k' + 1 ∨ k = k' + 2 := by decide
  rw [disjoint_left]
  rintro y hy hy'
  refine hy'.2 (subset_closure ?_)
  rcases h1 k k' hk with rfl | rfl
  · exact Or.inl hy.1
  · exact Or.inr hy.1

/-- **The volume of the targets with one excluded label.** -/
theorem volume_oneLeft (hX : IsOpen X) (hXt : Thin X) {V : Option (Fin 3) → Set E} (hV : ∀ t, IsOpen (V t))
    (hVd : ∀ t t', t ≠ t' → Disjoint (V t) (V t')) (j : ℕ) (hocc : ∀ t, occupied a X j t ⊆ closure (V t)) (k : Fin 3) :
    volume X + (volume (occupied a X j (some (k + 1))) + volume (occupied a X j (some (k + 2)))) ≤
      volume (oneLeft a X j k) + (volume (occupied a X (j + 1) (some (k + 1))) + volume (occupied a X (j + 1) (some (k + 2)))) := by
  have hopen := isOpen_occupied (a := a) hX
  have hpre : ∀ (e : E ≃ᵢ E) {A : Set E}, IsOpen A → volume (e ⁻¹' A) = volume A := fun e A hA =>
    (measurePreserving_isometry e).measure_preimage hA.measurableSet.nullMeasurableSet
  -- the excluded targets
  have h1 : volume (excluded a X j k) =
      volume X + (volume (occupied a X j (some (k + 1))) + volume (occupied a X j (some (k + 2)))) := by
    have hd : ∀ {t t' : Option (Fin 3)}, t ≠ t' → Disjoint (occupied a X j t) (occupied a X j t') := fun ht =>
      occupied_disjoint hX hV hVd hocc ht
    have hne : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
    have hd1 : Disjoint (occupied a X j (some (k + 1))) (occupied a X j (some (k + 2))) := hd fun h => hne k (Option.some.inj h)
    have hd2 : Disjoint X (occupied a X j (some (k + 1)) ∪ occupied a X j (some (k + 2))) := by
      have h2 := fun i : Fin 3 => hd (t := none) (t' := some i) (by simp)
      simp only [occupied_none] at h2
      exact disjoint_union_right.2 ⟨h2 _, h2 _⟩
    rw [excluded_eq, hpre _ (hX.union ((hopen j _).union (hopen j _))), measure_union hd2 ((hopen j _).union (hopen j _)).measurableSet,
      measure_union hd1 (hopen j _).measurableSet]
  -- two excluded labels
  have h2 : ∀ k : Fin 3, volume (excluded a X j (k + 1) ∩ excluded a X j (k + 2)) = volume (occupied a X (j + 1) (some k)) := fun k => by
    rw [pair_eq, hpre _ (hopen (j + 1) _)]
  have h3 : volume (excluded a X j k ∩ excluded a X j (k + 1)) = volume (occupied a X (j + 1) (some (k + 2))) := by
    have h4 : ∀ k : Fin 3, k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by decide
    have h5 := h2 (k + 2)
    rwa [(h4 k).1, (h4 k).2] at h5
  have h4 : volume (excluded a X j k ∩ excluded a X j (k + 2)) = volume (occupied a X (j + 1) (some (k + 1))) := by
    have h5 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k := by decide
    have h6 := h2 (k + 1)
    rwa [(h5 k).1, (h5 k).2, inter_comm] at h6
  -- the boundary has volume zero
  set U := excluded a X j (k + 1) ∪ excluded a X j (k + 2) with hU
  have h5 : volume (frontier U) = 0 := (thin_excluded (thin_occupied hXt j) _).union (thin_excluded (thin_occupied hXt j) _)
  have h6 : excluded a X j k ⊆ oneLeft a X j k ∪ ((excluded a X j k ∩ excluded a X j (k + 2) ∪ excluded a X j k ∩ excluded a X j (k + 1)) ∪
      frontier U) := by
    intro y hy
    by_cases h7 : y ∈ closure U
    · by_cases h8 : y ∈ U
      · rcases h8 with h8 | h8
        · exact Or.inr (Or.inl (Or.inr ⟨hy, h8⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨hy, h8⟩))
      · exact Or.inr (Or.inr ⟨h7, fun h9 => h8 (interior_subset h9)⟩)
    · exact Or.inl ⟨hy, h7⟩
  rw [← h1]
  calc volume (excluded a X j k) ≤ _ := measure_mono h6
    _ ≤ volume (oneLeft a X j k) + ((volume (excluded a X j k ∩ excluded a X j (k + 2)) + volume (excluded a X j k ∩ excluded a X j (k + 1))) +
        volume (frontier U)) := (measure_union_le _ _).trans (by
          gcongr
          exact (measure_union_le _ _).trans (by
            gcongr
            exact measure_union_le _ _))
    _ = _ := by rw [h5, add_zero, h3, h4]

end Paper4
