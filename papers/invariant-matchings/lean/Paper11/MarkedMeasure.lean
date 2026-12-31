import Mathlib.MeasureTheory.Measure.Prod
import Paper11.Dress

/-!
# Paper 11: the measure on the marked trees, Lemmas 11 and 12 (Section 6.5)

From a measure on the unmarked trees we get a measure on the marked trees by drawing the marks at random. It is invariant under the old edges if the
measure on the unmarked trees is (Lemma 11). The missing mark at the root is independent of the unmarked tree (Lemma 12).
-/

namespace Paper11

open Set Function MeasureTheory Paper3 Topology
open scoped OnePoint

namespace Kind

variable {d : ℕ} {K : Kind d}

instance instMeasurableT : MeasurableSpace K.T := borel K.T
instance instBorelT : BorelSpace K.T := ⟨rfl⟩
instance : BorelSpace K.Marks := inferInstance
instance : BorelSpace K.H := inferInstance

variable (K) in
/-- The random choices for the marks. -/
noncomputable abbrev P : Measure (Idx K.Col d → Row d) := choices K.Col K.pos_d

theorem measurable_edgePos (w : RWord K.Col) (c : K.Col) : Measurable fun x : K.T => edgePos x w c :=
  ((isLocallyConstant_slots w).comp fun A => posIn K.pos_d A (some c)).continuous.measurable

theorem measurable_dress {T : Type*} [MeasurableSpace T] {f : T → K.T} (hf : Measurable f) {R : T → RWord K.Col → Row d} (hR : Measurable R) :
    Measurable fun q => dress (f q) (R q) := by
  classical
  refine measurable_pi_iff.2 fun w => measurable_pi_iff.2 fun s => ?_
  have h1 : (fun q => dress (f q) (R q) w s) = fun q => if s ∈ slots (f q) w then ((R q w).mark (slotPos (f q) w s) : Mk) else ∞ := by
    funext q
    by_cases h : s ∈ slots (f q) w
    · rw [dress_of_mem h, ite_eq_left h]
    · rw [dress_of_notMem h, ite_eq_right h]
  rw [h1]
  refine Measurable.ite (hf (isClopen_mem_slots w s).2.measurableSet) ?_ measurable_const
  have h2 : Measurable fun q => slotPos (f q) w s :=
    ((isLocallyConstant_slots w).comp fun A => posIn K.pos_d A s).continuous.measurable.comp hf
  exact (Measurable.of_discrete (f := fun p : Row d × Fin d => ((p.1.mark p.2 : ℤ) : Mk))).comp (((measurable_pi_apply w).comp hR).prodMk h2)

/-- The drawn tree is measurable in the unmarked tree and the random choices. -/
theorem measurable_draw : Measurable fun q : K.T × (Idx K.Col d → Row d) => draw q.1 q.2 :=
  (measurable_fst.prodMk (measurable_dress measurable_fst (measurable_pi_iff.2 fun w =>
    measurable_rows (pos := fun q : K.T × (Idx K.Col d → Row d) => edgePos q.1) (fun w c => (measurable_edgePos w c).comp measurable_fst)
      measurable_snd w))).subtype_mk

theorem measurable_draw_right (x : K.T) : Measurable fun ω : Idx K.Col d → Row d => draw x ω := measurable_draw.comp measurable_prodMk_left

/-- **The marked measure.** -/
noncomputable def marked (ν : Measure K.T) : Measure K.H := (ν.prod K.P).map fun q => draw q.1 q.2

variable (ν : Measure K.T) [IsFiniteMeasure ν]

theorem marked_apply {A : Set K.H} (hA : MeasurableSet A) : marked ν A = ∫⁻ x, K.P {ω | draw x ω ∈ A} ∂ν := by
  rw [marked, Measure.map_apply measurable_draw hA, Measure.prod_apply (measurable_draw hA)]; rfl

instance instFiniteMarked : IsFiniteMeasure (marked ν) := by rw [marked]; infer_instance

/-- **Forgetting the marks gives back the measure on the unmarked trees.** -/
theorem map_forget : (marked ν).map forget = ν := by
  rw [marked, Measure.map_map continuous_forget.measurable measurable_draw]
  change (ν.prod K.P).map Prod.fst = ν
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- **The trees with infinite marks have measure zero.** -/
theorem marked_zset : marked ν (zset (K := K)) = 0 := by
  rw [marked_apply ν isClosed_zset.measurableSet, lintegral_congr fun x => ?_, lintegral_zero]
  rw [show {ω : Idx K.Col d → Row d | draw x ω ∈ zset (K := K)} = ∅ from eq_empty_iff_forall_notMem.2 fun ω => draw_notMem x ω, measure_empty]

/-- The marks drawn after the root was moved have the law of the marks drawn before. -/
theorem law_turn {c : K.Col} {x : K.T} (h : x ∈ act c) {A : Set K.H} (hA : MeasurableSet A) :
    K.P {ω | turnFun c (draw x ω) ∈ A} = K.P {ω | draw (K.spec.fullTurn c x) ω ∈ A} := by
  obtain ⟨A', hA', rfl⟩ := hA
  -- the marked tree as a function of the rows
  let G : (RWord K.Col → Row d) → K.T × K.Marks := fun R => (K.spec.fullTurn c x, dress (K.spec.fullTurn c x) R)
  have hG : Measurable G := measurable_const.prodMk (measurable_dress measurable_const measurable_id)
  have hR : ∀ x : K.T, Measurable (rows (edgePos x) : (Idx K.Col d → Row d) → RWord K.Col → Row d) := fun x =>
    measurable_pi_iff.2 fun w => measurable_rows (pos := fun _ => edgePos x) (fun _ _ => measurable_const) measurable_id w
  have hR' : Measurable fun (ω : Idx K.Col d → Row d) (w : RWord K.Col) => rows (edgePos x) ω (w.step c) :=
    measurable_pi_iff.2 fun w => (measurable_pi_apply _).comp (hR x)
  have h1 := law_rows_step K.pos_d (edgePos (K.spec.fullTurn c x)) c
  have h2 : (fun w => edgePos (K.spec.fullTurn c x) (w.step c)) = edgePos x := funext fun w => by rw [edgePos_turn h, RWord.step_invol]
  rw [h2] at h1
  have h3 := congrArg (fun μ : Measure (RWord K.Col → Row d) => μ (G ⁻¹' A')) h1
  simp only [Measure.map_apply hR' (hG hA'), Measure.map_apply (hR _) (hG hA')] at h3
  have h4 : {ω : Idx K.Col d → Row d | turnFun c (draw x ω) ∈ (Subtype.val ⁻¹' A' : Set K.H)} =
      (fun (ω : Idx K.Col d → Row d) (w : RWord K.Col) => rows (edgePos x) ω (w.step c)) ⁻¹' (G ⁻¹' A') := by
    ext ω
    change (turnFun c (draw x ω)).1 ∈ A' ↔ _
    rw [turn_draw h]; rfl
  rw [h4]
  exact h3

/-- **Lemma 11 (invariance).** If the measure on the unmarked trees is invariant under the old edges, so is the marked measure. -/
theorem lemma11 {c : K.Col} (h : ν.map (K.spec.fullTurn c) = ν) : (marked ν).map (turnFun c) = marked ν := by
  ext A hA
  have hc := (continuous_turnFun (K := K) c).measurable
  rw [Measure.map_apply hc hA, marked_apply ν (hc hA), marked_apply ν hA]
  have h1 : ∀ x, K.P {ω | draw x ω ∈ turnFun c ⁻¹' A} = K.P {ω | draw (K.spec.fullTurn c x) ω ∈ A} := fun x => by
    by_cases hx : x ∈ act c
    · exact law_turn hx hA
    · rw [show K.spec.fullTurn c x = x from K.spec.fullTurn_of_not_active c hx]
      congr 1
      ext ω
      change turnFun c (draw x ω) ∈ A ↔ _
      rw [turnFun_of_notMem hx]; rfl
  rw [lintegral_congr h1]
  have h2 : Measurable fun x : K.T => K.P {ω | draw x ω ∈ A} := measurable_measure_prodMk_left (measurable_draw hA)
  conv_rhs => rw [← h]
  rw [lintegral_map h2 (K.spec.fullTurn c).continuous.measurable]

/-- The lift of a set of unmarked trees to the slice with the missing mark `r` at the root. -/
def lift (V : Set K.T) (r : ℤ) : Set K.H := {p | forget p ∈ V ∧ mark p RWord.nil none = r}

theorem measurableSet_lift {V : Set K.T} (hV : MeasurableSet V) (r : ℤ) : MeasurableSet (lift V r) :=
  (continuous_forget.measurable hV).inter ((continuous_mark _ _).measurable (Mk.isOpen_singleton r).measurableSet)

/-- **Lemma 12.** Given an unmarked tree whose root is a terminal, the missing mark of the root is `r` with probability `χ r / d`. This does not depend on
the tree, so the missing mark is independent of it. -/
theorem lemma12 {x : K.T} (hx : x ∈ K.terminals) (r : ℤ) : K.P {ω | mark (draw x ω) RWord.nil none = r} = ENNReal.ofReal (χ d r / d : ℚ) := by
  have h1 : {ω : Idx K.Col d → Row d | mark (draw x ω) RWord.nil none = r} = Set.pi ({none} : Finset (Idx K.Col d)) fun _ =>
      {ρ : Row d | ρ.mark (slotPos x RWord.nil none) = r} := by
    ext ω
    rw [mem_ofPred_eq, mark_draw ω hx, rows_nil, Finset.coe_singleton, singleton_pi, mem_preimage, mem_ofPred_eq, OnePoint.coe_eq_coe]
  rw [h1, P, choices, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, Finset.prod_singleton]
  exact Row.law_mark K.pos_d _ r

/-- **Proposition 7, part 3.** The lift of a Borel set of terminals to the slice `r` has the measure of that set times `χ r / d`. -/
theorem marked_lift {V : Set K.T} (hV : MeasurableSet V) (hVt : V ⊆ K.terminals) (r : ℤ) :
    marked ν (lift V r) = ENNReal.ofReal (χ d r / d : ℚ) * ν V := by
  classical
  rw [marked_apply ν (measurableSet_lift hV r)]
  have h1 : ∀ x, K.P {ω | draw x ω ∈ lift V r} = V.indicator (fun _ => ENNReal.ofReal (χ d r / d : ℚ)) x := fun x => by
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, ← lemma12 (hVt hx) r]
      congr 1
      ext ω
      exact and_iff_right hx
    · rw [indicator_of_notMem hx, show {ω : Idx K.Col d → Row d | draw x ω ∈ lift V r} = ∅ from eq_empty_iff_forall_notMem.2 fun ω h => hx h.1, measure_empty]
  rw [lintegral_congr h1, lintegral_indicator hV, setLIntegral_const]

end Kind

end Paper11
