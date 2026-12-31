import Paper11.Charge
import Paper11.FarMarks

/-!
# Paper 11: rational and positive masses of clopen sets (Section 6.6)

Given an unmarked tree, the drawn tree belongs to a clopen set with a rational probability: if the set does not contain the tree with infinite marks, only
finitely many choices of the rows in a ball occur, and otherwise we pass to the complement. The probability is positive as soon as the set contains a tree
over the given unmarked tree: finite marks have positive probability, and infinite marks can be replaced by large ones.
-/

namespace Paper11

open Set Function Paper3 Topology MeasureTheory
open scoped OnePoint ENNReal

/-- The number is rational and not negative. -/
def IsRat (e : ℝ≥0∞) : Prop := ∃ q : ℚ, 0 ≤ q ∧ e = ENNReal.ofReal q

namespace IsRat

theorem zero : IsRat 0 := ⟨0, le_rfl, by simp⟩

theorem add {a b : ℝ≥0∞} (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  exact ⟨p + q, add_nonneg hp hq, by rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast hp) (by exact_mod_cast hq)]⟩

theorem mul {a b : ℝ≥0∞} (ha : IsRat a) (hb : IsRat b) : IsRat (a * b) := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  exact ⟨p * q, mul_nonneg hp hq, by rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast hp)]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞} (h : ∀ i ∈ s, IsRat (f i)) : IsRat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem one_sub {a : ℝ≥0∞} (ha : IsRat a) (h1 : a ≤ 1) : IsRat (1 - a) := by
  obtain ⟨q, hq, rfl⟩ := ha
  have h2 : (q : ℝ) ≤ 1 := by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
  refine ⟨1 - q, sub_nonneg.2 (by exact_mod_cast h2), ?_⟩
  rw [Rat.cast_sub, Rat.cast_one, ENNReal.ofReal_sub _ (by exact_mod_cast hq), ENNReal.ofReal_one]

end IsRat

/-- Along a path the index of the block changes by less than `d` in each step. -/
theorem abs_rows_le {Col : Type*} {d : ℕ} (pos : RWord Col → Col → Fin d) (ω : Idx Col d → Row d) (w : RWord Col) :
    |(rows pos ω w).1| ≤ |(ω none).1| + d * w.1.length := by
  induction w using Wd.induct with
  | h0 => rw [rows_nil]; simp [RWord.nil]
  | h1 w c hc ih =>
    have h1 := Wd.length_parent_lt hc
    have h2 : (rows pos ω w).1 = (rows pos ω w.parent).1 + ((rows pos ω w.parent).2 (pos w.parent c) : ℕ) -
        ((rows pos ω w).2 (pos w c) : ℕ) := by rw [rows_of_last pos ω hc]; rfl
    have h3 := ((rows pos ω w.parent).2 (pos w.parent c)).2
    have h4 := ((rows pos ω w).2 (pos w c)).2
    have h5 : |(rows pos ω w).1| ≤ |(rows pos ω w.parent).1| + d := by
      rw [h2]
      rcases abs_cases (rows pos ω w.parent).1 with h6 | h6 <;> rw [abs_le] <;> omega
    have h6 : (d : ℤ) * w.parent.1.length + d ≤ d * w.1.length := by
      have h7 : ((w.parent.1.length : ℤ) + 1) ≤ w.1.length := by exact_mod_cast h1
      nlinarith
    linarith

namespace Kind

variable {d : ℕ} {K : Kind d}

/-- The rows in a finite set of vertices. -/
noncomputable def rowsOn (x : K.T) (S : Finset (RWord K.Col)) (ω : Idx K.Col d → Row d) : S → Row d := fun w => rows (edgePos x) ω w

theorem measurable_rowsOn (x : K.T) (S : Finset (RWord K.Col)) : Measurable (rowsOn x S) :=
  measurable_pi_iff.2 fun w => measurable_rows (pos := fun _ => edgePos x) (fun _ _ => measurable_const) measurable_id w.1

/-- A prescription of the rows in a finite set has a rational probability. -/
theorem isRat_rowsOn (x : K.T) {S : Finset (RWord K.Col)} (hS : Wd.Closed S) (σ : S → Row d) : IsRat (K.P (rowsOn x S ⁻¹' {σ})) := by
  classical
  let τ : RWord K.Col → Row d := fun w => if hw : w ∈ S then σ ⟨w, hw⟩ else (0, 1)
  have h1 : rowsOn x S ⁻¹' {σ} = {ω | ∀ w ∈ S, rows (edgePos x) ω w = τ w} := by
    ext ω
    rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro h w hw
      have h2 := congrFun h ⟨w, hw⟩
      simp only [τ, dite_eq_left hw]
      exact h2
    · intro h
      funext w
      have h2 := h w.1 w.2
      simp only [τ, dite_eq_left w.2] at h2
      exact h2
  rw [h1]
  by_cases h : ∀ w ∈ S, Fits (edgePos x) τ w
  · exact ⟨_, Finset.prod_nonneg fun w _ => (div_pos (wt_none_pos _) (edgeMass_pos K.pos_d _ _ _)).le, prob_rows K.pos_d (edgePos x) τ hS h⟩
  · rw [P, prob_rows_of_not K.pos_d (edgePos x) τ hS h]; exact IsRat.zero

/-- The event for a set that does not contain the tree with infinite marks. -/
theorem isRat_event_aux {U : Set K.H} (hU : IsClopen U) (x : K.T) (hx : inf x ∉ U) : IsRat (K.P {ω | draw x ω ∈ U}) := by
  classical
  obtain ⟨b, hb⟩ := exists_far hU
  obtain ⟨V, -, hxV, n, hn⟩ := exists_near hU x
  let S := Wd.ball (Col := K.Col) n
  let E : Set (Idx K.Col d → Row d) := {ω | draw x ω ∈ U}
  -- the rows in the ball decide
  have h1 : ∀ ω ω', rowsOn x S ω = rowsOn x S ω' → (ω ∈ E ↔ ω' ∈ E) := fun ω ω' h =>
    hn _ _ hxV hxV (mark_draw_congr (fun _ _ => rfl) fun w hw => congrFun h ⟨w, hw⟩)
  -- only finitely many choices occur
  have h2 : (rowsOn x S '' E).Finite := by
    have h3 : ∀ B : ℤ, {ρ : Row d | |ρ.1| ≤ B}.Finite := fun B =>
      ((finite_Icc (-B) B).prod (finite_univ (α := Equiv.Perm (Fin d)))).subset fun ρ hρ => ⟨abs_le.1 hρ, mem_univ _⟩
    refine (Set.Finite.pi' fun w : S => h3 (b + d + d * w.1.1.length)).subset ?_
    rintro _ ⟨ω, hω, rfl⟩ w
    refine (abs_rows_le (edgePos x) ω w.1).trans ?_
    have h4 : |(ω none).1| ≤ b + d := by
      by_contra h5
      refine hx ((hb (draw x ω) fun s hs m hm => ?_).1 hω)
      rw [mark_draw (x := x) ω hs, OnePoint.coe_eq_coe, rows_nil, Row.mark] at hm
      have h6 := ((ω none).2 (slotPos x RWord.nil s)).2
      rw [← hm]
      rcases abs_cases (ω none).1 with h7 | h7 <;>
        rcases abs_cases ((ω none).1 + ((ω none).2 (slotPos x RWord.nil s) : ℕ)) with h8 | h8 <;> omega
    linarith
  have h3 : E = ⋃ σ ∈ h2.toFinset, rowsOn x S ⁻¹' {σ} := by
    ext ω
    simp only [mem_iUnion, Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, exists_prop, exists_eq_right']
    exact ⟨fun h => ⟨ω, h, rfl⟩, fun ⟨ω', h, h4⟩ => (h1 ω' ω h4).1 h⟩
  change IsRat (K.P E)
  rw [h3, measure_biUnion_finset (fun σ _ τ _ hστ => ?_) fun σ _ => measurable_rowsOn x S (measurableSet_singleton σ)]
  · exact IsRat.sum _ fun σ _ => isRat_rowsOn x (Wd.closed_ball n) σ
  · exact disjoint_left.2 fun ω h4 h5 => hστ (h4.symm.trans h5)

/-- **Given the unmarked tree, a clopen set has a rational probability.** -/
theorem isRat_event {U : Set K.H} (hU : IsClopen U) (x : K.T) : IsRat (K.P {ω | draw x ω ∈ U}) := by
  by_cases hx : inf x ∈ U
  · have h1 := isRat_event_aux hU.compl x (not_not.2 hx)
    have h2 : {ω : Idx K.Col d → Row d | draw x ω ∈ U} = {ω | draw x ω ∈ Uᶜ}ᶜ := by ext ω; simp
    rw [h2]
    exact (congrArg IsRat (prob_compl_eq_one_sub (measurable_draw_right x hU.compl.2.measurableSet))).mpr (h1.one_sub prob_le_one)
  · exact isRat_event_aux hU x hx

/-- **The mass of a clopen set is rational.** -/
theorem isRat_marked (ν : Measure K.T) [IsFiniteMeasure ν] (hν : ∀ V, IsClopen V → IsRat (ν V)) {U : Set K.H} (hU : IsClopen U) : IsRat (marked ν U) := by
  classical
  obtain ⟨n, V, E, hV, hne, hd, hc, hE, -⟩ := IsLocallyConstant.exists_levels (isLocallyConstant_event hU)
  rw [marked_apply ν hU.2.measurableSet]
  have h1 : ∀ x : K.T, K.P {ω | draw x ω ∈ U} = ∑ i, (V i).indicator (fun _ => K.P (E i)) x := fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ i, V i)
    rw [Finset.sum_eq_single i, indicator_of_mem hi, ← hE i x hi]
    · intro j _ hj
      exact indicator_of_notMem (fun h => disjoint_left.1 (hd hj) h hi) _
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [lintegral_congr h1, lintegral_finsetSum _ fun i _ => measurable_const.indicator (hV i).2.measurableSet]
  refine IsRat.sum _ fun i _ => ?_
  rw [lintegral_indicator (hV i).2.measurableSet, setLIntegral_const]
  obtain ⟨x, hx⟩ := hne i
  exact (by rw [← hE i x hx]; exact isRat_event hU x : IsRat (K.P (E i))).mul (hν _ (hV i))

/-- The event has positive probability if the set contains a tree with finite marks over the given unmarked tree. -/
theorem event_pos_aux {U : Set K.H} (hU : IsClopen U) {x : K.T} {ω : Idx K.Col d → Row d} (h : draw x ω ∈ U) : 0 < K.P {ω | draw x ω ∈ U} := by
  obtain ⟨V, -, hxV, n, hn⟩ := exists_near hU x
  have h1 : {ω' | ∀ w ∈ Wd.ball n, rows (edgePos x) ω' w = rows (edgePos x) ω w} ⊆ {ω | draw x ω ∈ U} := fun ω' hω' =>
    (hn (draw x ω') (draw x ω) hxV hxV (mark_draw_congr (fun _ _ => rfl) hω')).2 h
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  have hS := Wd.closed_ball (Col := K.Col) n
  rw [P, prob_rows K.pos_d (edgePos x) (rows (edgePos x) ω) hS ((rows_eq_iff _ ω _ hS).1 fun _ _ => rfl).1, ENNReal.ofReal_pos]
  exact_mod_cast Finset.prod_pos fun w _ => div_pos (wt_none_pos _) (edgeMass_pos K.pos_d _ _ _)

/-- **The event has positive probability if the set contains a tree over the given unmarked tree.** -/
theorem event_pos {U : Set K.H} (hU : IsClopen U) {p : K.H} (hp : p ∈ U) : 0 < K.P {ω | draw (forget p) ω ∈ U} := by
  by_cases hz : p ∈ zset
  · -- replace the infinite marks by large ones
    obtain ⟨b, hb⟩ := exists_far hU
    let ω : Idx K.Col d → Row d := fun _ => (max b 0 + 1, 1)
    refine event_pos_aux hU (ω := ω) ((hb (draw (forget p) ω) fun s hs m hm => ?_).2 ?_)
    · rw [mark_draw (x := forget p) ω hs, OnePoint.coe_eq_coe, rows_nil, Row.mark] at hm
      have h1 := le_max_left b 0
      have h2 := le_max_right b 0
      change max b 0 + 1 + _ = m at hm
      rw [← hm, abs_of_nonneg (by positivity)]
      have h3 : (0 : ℤ) ≤ (((ω none).2 (slotPos (forget p) RWord.nil s) : ℕ) : ℤ) := by positivity
      omega
    · rw [forget_draw, inf_forget hz]; exact hp
  · obtain ⟨ω, hω⟩ := exists_draw hz
    exact event_pos_aux hU (ω := ω) (by rw [hω]; exact hp)

/-- **Every nonempty clopen set has positive mass.** -/
theorem marked_pos (ν : Measure K.T) [IsFiniteMeasure ν] (hν : ∀ V, IsClopen V → V.Nonempty → 0 < ν V) {U : Set K.H} (hU : IsClopen U) (hne : U.Nonempty) :
    0 < marked ν U := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨V, hV, hx, h⟩ := exists_draw_iff hU (forget p)
  obtain ⟨W, hW, hxW, hWV⟩ := (isTopologicalBasis_isClopen (X := K.T)).exists_subset_of_mem_open hx hV
  have h1 : ∫⁻ _ in W, K.P {ω | draw (forget p) ω ∈ U} ∂ν ≤ marked ν U := by
    rw [marked_apply ν hU.2.measurableSet]
    refine le_trans (le_of_eq (setLIntegral_congr_fun (IsClopen.isOpen hW).measurableSet fun y hy => ?_)) (setLIntegral_le_lintegral W _)
    congr 1
    ext ω
    exact (h y (hWV hy) ω).symm
  rw [setLIntegral_const] at h1
  exact lt_of_lt_of_le (ENNReal.mul_pos (event_pos hU hp).ne' (hν W hW ⟨_, hxW⟩).ne') h1

/-! ### Part 5 of Proposition 7 -/

/-- **Proposition 7, part 5.** Far out in the slices a clopen set of marked terminals is a lift. -/
theorem exists_lift {U : Set K.H} (hU : IsClopen U) (hUt : U ⊆ forget ⁻¹' K.terminals) :
    ∃ b : ℤ, ∀ r : ℤ, b < |r| → {p | p ∈ U ∧ mark p RWord.nil none = r} = lift (inf ⁻¹' U) r := by
  obtain ⟨b, hb⟩ := exists_far hU
  refine ⟨b + d, fun r hr => ?_⟩
  ext p
  refine and_congr_left fun hp => ?_
  by_cases ht : none ∈ slots (forget p) RWord.nil
  · refine hb p fun s hs n hn => ?_
    by_cases h1 : s = none
    · rw [h1, hp, OnePoint.coe_eq_coe] at hn
      rw [← hn]; omega
    · rcases p.2.near RWord.nil s hs none ht h1 with ⟨h2, -⟩ | ⟨m, m', h2, h3, -, h4⟩
      · exact absurd (hn.symm.trans h2) (OnePoint.coe_ne_infty _)
      · rw [OnePoint.coe_injective (hn.symm.trans h2)]
        rw [← OnePoint.coe_injective (hp.symm.trans h3)] at h4
        have h5 := K.pos_d
        rcases abs_cases m with h6 | h6 <;> rcases abs_cases r with h7 | h7 <;> rcases abs_cases (m - r) with h8 | h8 <;> omega
  · refine iff_of_false (fun h => ht (hUt h)) fun h => ht ?_
    have h1 : inf (forget p) ∈ forget ⁻¹' K.terminals := hUt h
    exact h1

end Kind

end Paper11
