import Paper11.RowProcess

/-!
# Paper 11, Lemma 11 (Section 6.5): the random marks do not depend on the root

The probability of prescribed rows on a finite set of vertices is symmetric in the two ends of every edge. So the rows that are drawn from the other end of
an edge at the root have the same law. This is stated for an arbitrary assignment `pos` of slots.
-/

namespace Paper11

open Finset MeasureTheory Paper3

variable {Col : Type*} {d : ℕ}

section Measurable

variable {T : Type*} [MeasurableSpace T]

theorem measurable_choice {f : T → Fin d × ℤ} (hf : Measurable f) {g : T → Idx Col d → Row d} (hg : Measurable g) (w : RWord Col) :
    Measurable fun x => g x (some (w, f x)) := by
  refine measurable_to_countable' fun ρ => ?_
  have h1 : (fun x => g x (some (w, f x))) ⁻¹' {ρ} = ⋃ j : Fin d × ℤ, f ⁻¹' {j} ∩ (fun x => g x (some (w, j))) ⁻¹' {ρ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
  rw [h1]
  exact MeasurableSet.iUnion fun j => (hf (measurableSet_singleton j)).inter (((measurable_pi_apply _).comp hg) (measurableSet_singleton ρ))

/-- The rows are measurable in the slots and the random choices. -/
theorem measurable_rows {pos : T → RWord Col → Col → Fin d} (hpos : ∀ w c, Measurable fun x => pos x w c) {g : T → Idx Col d → Row d}
    (hg : Measurable g) (w : RWord Col) : Measurable fun x => rows (pos x) (g x) w := by
  induction w using Wd.induct with
  | h0 => simp only [rows_nil]; exact (measurable_pi_apply _).comp hg
  | h1 w c hc ih =>
    have h1 : Measurable fun x => (rows (pos x) (g x) w.parent).mark (pos x w.parent c) :=
      (Measurable.of_discrete (f := fun q : Row d × Fin d => q.1.mark q.2)).comp (ih.prodMk (hpos _ c))
    have h2 := measurable_choice ((hpos w c).prodMk h1) hg w
    simp only [rows_of_last _ _ hc]
    exact (Measurable.of_discrete (f := fun q : Fin d × ℤ × Row d => Row.fix q.1 q.2.1 q.2.2)).comp ((hpos w c).prodMk (h1.prodMk h2))

end Measurable

variable [DecidableEq Col] [Finite Col]

/-- Prescribed rows fit together at the vertices of `S` for one root if and only if they do for the other. -/
theorem fits_step (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) (c : Col) {S : Finset (RWord Col)}
    (hc : ∀ w, w.step c ∈ S ↔ w ∈ S) (h : ∀ w ∈ S, Fits pos σ w) : ∀ w ∈ S, Fits (fun w => pos (w.step c)) (fun w => σ (w.step c)) w := by
  intro w hw a ha
  by_cases h1 : w = RWord.single c
  · -- the edge between the two roots
    subst h1
    rw [Wd.last_single, Option.some.injEq] at ha
    subst ha
    have h2 := h (RWord.single c) hw c (Wd.last_single c)
    rw [Wd.parent_single] at h2 ⊢
    simp only [RWord.step_nil, RWord.step_single_self]
    exact h2.symm
  · have h0 : w ≠ RWord.nil := fun h2 => by rw [h2, Wd.last_nil] at ha; cases ha
    obtain ⟨h2, h3⟩ := Wd.last_step h0 h1
    have h4 := h (w.step c) ((hc w).2 hw) a (h2.trans ha)
    rwa [h3] at h4

/-- **The marked lists are drawn symmetrically.** The probability of prescribed rows on a finite set does not depend on the end of the edge at the root
from which the rows are drawn. -/
theorem prob_step (hd : 0 < d) (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) (c : Col) {S : Finset (RWord Col)} (hS : Wd.Closed S)
    (hc : ∀ w, w.step c ∈ S ↔ w ∈ S) :
    choices Col hd {ω | ∀ w ∈ S, rows (fun w => pos (w.step c)) ω w = σ (w.step c)} = choices Col hd {ω | ∀ w ∈ S, rows pos ω w = σ w} := by
  by_cases h : ∀ w ∈ S, Fits pos σ w
  · rw [prob_rows hd pos σ hS h, prob_rows hd (fun w => pos (w.step c)) (fun w => σ (w.step c)) hS (fits_step pos σ c hc h)]
    congr 2
    rw [prod_div_distrib, prod_div_distrib]
    congr 1
    · exact prod_nbij' (RWord.step c) (RWord.step c) (fun w hw => (hc w).2 hw) (fun w hw => (hc w).2 hw) (fun w _ => RWord.step_invol c w)
        (fun w _ => RWord.step_invol c w) fun w _ => rfl
    · -- the edge between the roots stays, the other edges move with their far ends
      let e : RWord Col → RWord Col := fun w => if w = RWord.nil ∨ w = RWord.single c then w else w.step c
      have he0 : ∀ {w}, w = RWord.nil ∨ w = RWord.single c → e w = w := fun hw => ite_eq_left hw
      have he1 : ∀ {w}, ¬(w = RWord.nil ∨ w = RWord.single c) → e w = w.step c := fun hw => ite_eq_right hw
      have he2 : ∀ {w}, ¬(w = RWord.nil ∨ w = RWord.single c) → ¬(w.step c = RWord.nil ∨ w.step c = RWord.single c) := fun {w} hw hw' => by
        rcases hw' with h1 | h1
        · exact hw (Or.inr (Wd.step_eq_nil.1 h1))
        · refine hw (Or.inl ?_)
          rw [← RWord.step_invol c w, h1, RWord.step_single_self]
      have hmem : ∀ w ∈ S, e w ∈ S := fun w hw => by
        by_cases h1 : w = RWord.nil ∨ w = RWord.single c
        · rwa [he0 h1]
        · rw [he1 h1]; exact (hc w).2 hw
      have hinv : ∀ w ∈ S, e (e w) = w := fun w _ => by
        by_cases h1 : w = RWord.nil ∨ w = RWord.single c
        · rw [he0 h1, he0 h1]
        · rw [he1 h1, he1 (he2 h1), RWord.step_invol]
      refine prod_nbij' e e hmem hmem hinv hinv fun w hw => ?_
      have hval : ∀ (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) {w a}, Wd.last w = some a →
          edgeMass pos σ w = χ d ((σ w).mark (pos w a)) / d := fun pos σ w a hw => by
        rw [edgeMass]; split
        · rename_i h; rw [hw] at h; cases h
        · rename_i c' h; rw [hw] at h; cases h; rfl
      by_cases h0 : w = RWord.nil
      · rw [he0 (Or.inl h0), h0]; rfl
      by_cases h1 : w = RWord.single c
      · rw [he0 (Or.inr h1), h1, hval _ _ (Wd.last_single c), hval _ _ (Wd.last_single c)]
        simp only [RWord.step_single_self]
        rw [h1] at hw
        rw [h _ hw c (Wd.last_single c), Wd.parent_single]
      · obtain ⟨a, ha⟩ : ∃ a, Wd.last w = some a := Option.ne_none_iff_exists'.1 fun h2 => h0 (Wd.last_eq_none.1 h2)
        rw [he1 (not_or.2 ⟨h0, h1⟩), hval _ _ ha, hval _ _ ((Wd.last_step h0 h1).1.trans ha)]
  · rw [prob_rows_of_not hd pos σ hS h, prob_rows_of_not hd _ _ hS]
    intro h1
    refine h ?_
    have h2 := fits_step (fun w => pos (w.step c)) (fun w => σ (w.step c)) c hc h1
    simpa only [RWord.step_invol] using h2

/-- **The law of the rows does not depend on the root.** The rows that are drawn after the root was moved along the edge with the color `c`, named from
the old root, have the law of the rows drawn from the old root. -/
theorem law_rows_step (hd : 0 < d) (pos : RWord Col → Col → Fin d) (c : Col) :
    (choices Col hd).map (fun ω w => rows (fun w => pos (w.step c)) ω (w.step c)) = (choices Col hd).map (rows pos) := by
  have hm : ∀ pos : RWord Col → Col → Fin d, Measurable (rows pos : (Idx Col d → Row d) → RWord Col → Row d) := fun pos =>
    measurable_pi_iff.2 fun w => measurable_rows (pos := fun _ => pos) (fun _ _ => measurable_const) measurable_id w
  have hm' : Measurable fun (ω : Idx Col d → Row d) (w : RWord Col) => rows (fun w => pos (w.step c)) ω (w.step c) :=
    measurable_pi_iff.2 fun w => (measurable_pi_apply (w.step c)).comp (hm _)
  -- it suffices to compare the rows at finitely many vertices
  refine IsProjectiveLimit.unique (P := fun I : Finset (RWord Col) => ((choices Col hd).map (rows pos)).map I.restrict) (fun I => ?_) fun I => rfl
  obtain ⟨n, hn⟩ := Wd.subset_ball I
  have hIS : I ⊆ Wd.twoBalls n c := hn.trans (Wd.ball_subset_twoBalls n c)
  have h1 : ∀ μ : Measure (RWord Col → Row d), μ.map I.restrict =
      (μ.map (Wd.twoBalls n c).restrict).map (Finset.restrict₂ (π := fun _ => Row d) hIS) := fun μ => by
    rw [Measure.map_map (Finset.measurable_restrict₂ hIS) (Finset.measurable_restrict _)]; rfl
  change _ = ((choices Col hd).map (rows pos)).map I.restrict
  rw [h1, h1 ((choices Col hd).map (rows pos))]
  congr 1
  refine Measure.ext_of_singleton fun τ => ?_
  -- a prescription of the rows on the finite set
  let σ : RWord Col → Row d := fun w => if hw : w ∈ Wd.twoBalls n c then τ ⟨w, hw⟩ else (0, 1)
  have hσ : ∀ f : RWord Col → Row d, (Wd.twoBalls n c).restrict f = τ ↔ ∀ w ∈ Wd.twoBalls n c, f w = σ w := fun f => by
    constructor
    · intro h w hw
      have h2 := congrFun h ⟨w, hw⟩
      simp only [σ, dite_eq_left hw]
      exact h2
    · intro h
      funext w
      have h2 := h w.1 w.2
      simp only [σ, dite_eq_left w.2] at h2
      exact h2
  rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton τ), Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton τ),
    Measure.map_apply hm' ((Finset.measurable_restrict _) (measurableSet_singleton τ)),
    Measure.map_apply (hm pos) ((Finset.measurable_restrict _) (measurableSet_singleton τ))]
  have h2 : (fun (ω : Idx Col d → Row d) (w : RWord Col) => rows (fun w => pos (w.step c)) ω (w.step c)) ⁻¹' ((Wd.twoBalls n c).restrict ⁻¹' {τ}) =
      {ω | ∀ w ∈ Wd.twoBalls n c, rows (fun w => pos (w.step c)) ω w = σ (w.step c)} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, hσ, Set.mem_ofPred_eq]
    constructor
    · intro h w hw
      have h3 := h (w.step c) (Wd.step_mem_twoBalls.2 hw)
      rwa [RWord.step_invol] at h3
    · intro h w hw
      have h3 := h (w.step c) (Wd.step_mem_twoBalls.2 hw)
      rwa [RWord.step_invol] at h3
  have h3 : rows pos ⁻¹' ((Wd.twoBalls n c).restrict ⁻¹' {τ}) = {ω : Idx Col d → Row d | ∀ w ∈ Wd.twoBalls n c, rows pos ω w = σ w} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, hσ, Set.mem_ofPred_eq]
  rw [h2, h3]
  exact prob_step hd pos σ c (Wd.closed_twoBalls n c) fun w => Wd.step_mem_twoBalls

end Paper11
