import Paper2.Marks

/-! Appendix A.1 after a family of oriented cycles has been selected.
The same partial involution interface as in Appendix A.2 is used here on
the nonrigid types. Distinct labels may induce parallel edges. -/

namespace Paper2.Marks.Moves

variable {I P : Type*} {d : ℕ} [MeasurableSpace P] (M : Moves I P d)

noncomputable def nextPoint (a : P → I) (x : P) := M.total (a x) x

/-- The least length of a word hitting the cycle locus is measurable.
A shortest word gives a strictly decreasing move away from the locus. -/
theorem distance_to_cycles [Countable I] (C : Set P) (hC : MeasurableSet C)
    (reach : ∀ x, ∃ w, walk M.total w x ∈ C) :
    ∃ r : P → ℕ, Measurable r ∧ (∀ x, r x = 0 ↔ x ∈ C) ∧
      ∀ x, x ∉ C → ∃ i, r (M.total i x) < r x := by
  classical
  let H (n : ℕ) := ⋃ w : List I, ⋃ _ : w.length = n, walk M.total w ⁻¹' C
  have hH (n) : MeasurableSet (H n) :=
    MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ =>
      measurable_walk M.measurable_total w hC
  have spec (x n) : x ∈ H n ↔ ∃ w, w.length = n ∧ walk M.total w x ∈ C := by
    simp [H]
  have hit (x) : ∃ n, x ∈ H n := by
    obtain ⟨w,hw⟩ := reach x
    exact ⟨w.length, (spec x _).mpr ⟨w,rfl,hw⟩⟩
  let r (x) := Nat.find (hit x)
  have shortest (x) : ∃ w, w.length = r x ∧ walk M.total w x ∈ C :=
    (spec x _).mp (Nat.find_spec (hit x))
  have minimal (x) (w) (hw : walk M.total w x ∈ C) : r x ≤ w.length :=
    Nat.find_min' (hit x) ((spec x _).mpr ⟨w,rfl,hw⟩)
  refine ⟨r, ?_, ?_, ?_⟩
  · apply measurable_to_countable'
    intro n
    have eq : r ⁻¹' {n} = H n \ ⋃ k, ⋃ _ : k < n, H k := by
      ext x
      simp [r, Nat.find_eq_iff]
    rw [eq]
    exact (hH n).diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hH _)
  · intro x
    constructor
    · intro he
      obtain ⟨w,hw,hx⟩ := shortest x
      obtain rfl := List.length_eq_zero_iff.mp (hw.trans he)
      exact hx
    · exact fun hx => Nat.eq_zero_of_le_zero (minimal x [] hx)
  · intro x hx
    obtain ⟨w,hw,hy⟩ := shortest x
    cases w using List.reverseRecOn with
    | nil => exact (hx hy).elim
    | append_singleton w i =>
      rw [walk_append] at hy
      refine ⟨i, (minimal (M.total i x) w hy).trans_lt ?_⟩
      rw [← hw]
      simp

variable [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- A measurable selection agrees with the designated move on C and
decreases distance everywhere else. -/
theorem choose_decreasing (C : Set P) (hC : MeasurableSet C)
    (a : P → I) (ha : Measurable a) (r : P → ℕ) (hr : Measurable r)
    (desc : ∀ x, x ∉ C → ∃ i, r (M.total i x) < r x) :
    ∃ b : P → I, Measurable b ∧ Set.EqOn b a C ∧
      ∀ x, x ∉ C → r (M.nextPoint b x) < r x := by
  classical
  let S (x : P) : Set I := if x ∈ C then {a x} else {i | r (M.total i x) < r x}
  have hS : Measurable S := by
    apply Measurable.ite hC
    · exact (measurable_of_countable fun i : I => ({i} : Set I)).comp ha
    · apply measurable_set_iff.mpr
      intro i
      exact measurableSet_setOfPred.mp (measurableSet_lt (hr.comp (M.measurable_total i)) hr)
  have hn (x) : (S x).Nonempty := by
    by_cases h : x ∈ C
    · rw [show S x = {a x} from ite_eq_left h]
      exact Set.singleton_nonempty _
    · rw [show S x = _ from ite_eq_right h]
      exact desc x h
  let pick (s : {s : Set I // s.Nonempty}) := s.property.some
  let b (x : P) := pick ⟨S x,hn x⟩
  have hb (x) : b x ∈ S x := (hn x).some_mem
  refine ⟨b, (measurable_of_countable pick).comp (hS.subtype_mk (h := hn)), ?_, ?_⟩
  · intro x hx
    simpa [S,hx] using hb x
  · intro x hx
    simpa [S,hx,nextPoint] using hb x


/-- **Lemma A.1, extension from the oriented cycles.** The supplied
color a has no requirements off C except measurability. The conclusion
compares labels, which permits a two-cycle using parallel edges. -/
theorem extend_cycles (C : Set P) (hC : MeasurableSet C) (a : P → I) (ha : Measurable a)
    (legal : ∀ x ∈ C, x ∈ M.dom (a x))
    (closed : ∀ x ∈ C, M.nextPoint a x ∈ C)
    (oriented : ∀ x ∈ C, a (M.nextPoint a x) ≠ a x)
    (periodic : ∀ x ∈ C, ∃ p : ℕ, 0 < p ∧ (M.nextPoint a)^[p] x = x)
    (reach : ∀ x, ∃ w, walk M.total w x ∈ C) :
    ∃ b : P → I, Measurable b ∧ Set.EqOn b a C ∧ (∀ x, x ∈ M.dom (b x)) ∧
      (∀ x, b (M.nextPoint b x) ≠ b x) ∧
      ∀ x, ∃ n p : ℕ, 0 < p ∧ ∀ k ≥ n, (M.nextPoint b)^[k+p] x = (M.nextPoint b)^[k] x := by
  obtain ⟨r,hr,hzero,hmove⟩ := M.distance_to_cycles C hC reach
  obtain ⟨b,hb,heq,hdec⟩ := M.choose_decreasing C hC a ha r hr hmove
  have same (x) (hx : x ∈ C) : M.nextPoint b x = M.nextPoint a x := by
    unfold nextPoint
    rw [heq hx]
  have stays (x) (hx : x ∈ C) : M.nextPoint b x ∈ C := by
    rw [same x hx]
    exact closed x hx
  have noninc (x) : r (M.nextPoint b x) ≤ r x := by
    by_cases h : x ∈ C
    · rw [(hzero _).mpr (stays x h)]
      exact Nat.zero_le _
    · exact (hdec x h).le
  refine ⟨b,hb,heq,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ C
    · rw [heq hx]
      exact legal x hx
    · by_contra h
      have eq : M.nextPoint b x = x := by simp [nextPoint,total,h]
      exact (hdec x hx).ne (congrArg r eq)
  · intro x
    by_cases hx : x ∈ C
    · rw [heq (stays x hx), same x hx, heq hx]
      exact oriented x hx
    · intro h
      have back : M.nextPoint b (M.nextPoint b x) = x := by
        change M.total (b (M.nextPoint b x)) (M.nextPoint b x) = _
        rw [h]
        exact M.inv_total (b x) x
      have bad := (noninc (M.nextPoint b x)).trans_lt (hdec x hx)
      rw [back] at bad
      exact (lt_irrefl _ bad)
  · intro x
    induction x using WellFounded.induction (measure r).wf with
    | h x ih =>
      by_cases hx : x ∈ C
      · obtain ⟨p,hp,period⟩ := periodic x hx
        have agrees (k : ℕ) :
            (M.nextPoint b)^[k] x = (M.nextPoint a)^[k] x ∧ (M.nextPoint b)^[k] x ∈ C := by
          induction k with
          | zero => exact ⟨rfl,hx⟩
          | succ k hk =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact ⟨(same _ hk.2).trans (congrArg (M.nextPoint a) hk.1), stays _ hk.2⟩
        refine ⟨0,p,hp,fun k _ => ?_⟩
        rw [Function.iterate_add_apply, (agrees p).1, period]
      · obtain ⟨n,p,hp,tail⟩ := ih (M.nextPoint b x) (hdec x hx)
        refine ⟨n+1,p,hp,?_⟩
        rintro (_ | k) hk
        · omega
        · rw [show k+1+p = (k+p)+1 by omega, Function.iterate_succ_apply,
            Function.iterate_succ_apply]
          exact tail k (by omega)


theorem measurable_nextPoint {b : P → I} (hb : Measurable b) :
    Measurable (M.nextPoint b) := by
  intro S hS
  have eq : M.nextPoint b ⁻¹' S = ⋃ i : I, b ⁻¹' {i} ∩ (M.total i ⁻¹' S) := by
    ext x
    simp [nextPoint]
  rw [eq]
  exact MeasurableSet.iUnion fun i =>
    (hb (measurableSet_singleton i)).inter (M.measurable_total i hS)

/-- Version with the color choice and the successor defined only on
the oriented cycles. The successor is determined by its edge label. -/
theorem extend_cycle_locus [Nonempty I] (C : Set P) (hC : MeasurableSet C)
    (a : C → I) (ha : Measurable a) (s : C → C)
    (legal : ∀ x : C, x.val ∈ M.dom (a x))
    (edge : ∀ x : C, M.total (a x) x.val = (s x).val)
    (oriented : ∀ x, a (s x) ≠ a x)
    (periodic : ∀ x, ∃ p : ℕ, 0 < p ∧ s^[p] x = x)
    (reach : ∀ x, ∃ w, walk M.total w x ∈ C) :
    ∃ b : P → I, Measurable b ∧ (∀ x : C, b x.val = a x) ∧ (∀ x, x ∈ M.dom (b x)) ∧
      (∀ x, b (M.nextPoint b x) ≠ b x) ∧
      ∀ x, ∃ n p : ℕ, 0 < p ∧ ∀ k ≥ n, (M.nextPoint b)^[k+p] x = (M.nextPoint b)^[k] x := by
  classical
  let i : I := Classical.choice inferInstance
  let A (x : P) := if hx : x ∈ C then a ⟨x,hx⟩ else i
  have hA : Measurable A := Measurable.dite ha
    (show Measurable (fun _ : (Cᶜ : Set P) => i) from measurable_const) hC
  have eq (x : C) : A x.val = a x := by simp [A, x.property]
  have step (x : C) : M.nextPoint A x.val = (s x).val := by
    unfold nextPoint
    rw [eq, edge]
  have hl (x) (hx : x ∈ C) : x ∈ M.dom (A x) := by
    change x ∈ M.dom (A (⟨x,hx⟩ : C).val)
    rw [eq]
    exact legal ⟨x,hx⟩
  have hc (x) (hx : x ∈ C) : M.nextPoint A x ∈ C := by
    change M.nextPoint A (⟨x,hx⟩ : C).val ∈ C
    rw [step]
    exact (s ⟨x,hx⟩).property
  have ho (x) (hx : x ∈ C) : A (M.nextPoint A x) ≠ A x := by
    change A (M.nextPoint A (⟨x,hx⟩ : C).val) ≠ A (⟨x,hx⟩ : C).val
    rw [step, eq, eq]
    exact oriented _
  have hp (x) (hx : x ∈ C) : ∃ p : ℕ, 0 < p ∧ (M.nextPoint A)^[p] x = x := by
    let y : C := ⟨x,hx⟩
    obtain ⟨p,hp,he⟩ := periodic y
    have iter (k : ℕ) : (M.nextPoint A)^[k] x = (s^[k] y).val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step]
    exact ⟨p,hp,(iter p).trans (congrArg Subtype.val he)⟩
  obtain ⟨b,hb,he,hrest⟩ := M.extend_cycles C hC A hA hl hc ho hp reach
  exact ⟨b,hb,fun x => (he x.property).trans (eq x),hrest⟩

end Paper2.Marks.Moves
