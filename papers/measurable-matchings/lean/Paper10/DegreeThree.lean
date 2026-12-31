import Paper10.FiveVertices
import Paper10.GeneralCase
import Mathlib.Tactic.IntervalCases

/-!
# Paper 10: the test function for five vertices (proof of Proposition 11, degree three)

On a component with five vertices and one outgoing edge the test function has the value `v` at the boundary vertex, `w` at its two
neighbors and one at the remaining two vertices. It decays by the factor `t = 1367 / 2500` through the layers. The equations at the two
types of interior vertices are `2 - 2 w = λ` and `3 w - v - 2 = λ w`, and at a boundary vertex `(3 - λ - t) v ≤ 2 w`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

namespace Five

/-- The numbers of the proof. -/
noncomputable def t : ℝ := 1367 / 2500
/-- The bound `λ = (1 - t) (2 - 1 / t)`. -/
noncomputable def lam : ℝ := 132561 / 1708750
/-- The value at the neighbors of a boundary vertex. -/
noncomputable def w : ℝ := 1 - lam / 2
/-- The value at a boundary vertex. -/
noncomputable def v : ℝ := (3 - lam) * w - 2

theorem lam_eq : lam = (1 - t) * (2 - 1 / t) := by norm_num [lam, t]
theorem eq_interior : 2 - 2 * w = lam := by rw [w]; ring
theorem eq_middle : 3 * w - v - 2 = lam * w := by rw [v]; ring
theorem boundary_lt : (3 - lam - t) * v < 2 * w := by norm_num [v, w, lam, t]
theorem v_pos : 0 < v := by norm_num [v, w, lam]
theorem v_lt_w : v < w := by norm_num [v, w, lam]
theorem w_lt_one : w < 1 := by norm_num [w, lam]
theorem two_mul_sq_lt : 2 * t ^ 2 < 1 := by norm_num [t]
theorem t_pos : 0 < t := by norm_num [t]
theorem t_lt_one : t < 1 := by norm_num [t]
theorem lt_lam : (6 : ℝ) / 91 < lam := by norm_num [lam]

end Five

open Five

variable {X : Type*} {G : SimpleGraph X} {U : Set X}

open Classical in
/-- The values of the test function on `U`. -/
noncomputable def fiveFun (G : SimpleGraph X) (U : Set X) (x : X) : ℝ :=
  if x ∈ U then if ∃ y, G.Adj x y ∧ y ∉ U then v else if ∃ b, G.Adj x b ∧ b ∈ U ∧ ∃ y, G.Adj b y ∧ y ∉ U then w else 1 else v * t

/-- The Laplacian at a vertex with three neighbors. -/
theorem lap_three (hfin : ∀ x, (G.neighborSet x).Finite) (f : X → ℝ) {x p q r : X} (h : G.neighborSet x = {p, q, r}) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : lap G f x = 3 * f x - (f p + f q + f r) := by
  classical
  have h1 : ({p, q, r} : Set X) = ({p, q, r} : Finset X) := by simp
  rw [lap_eq hfin, h, h1, Finset.tsum_subtype' _ fun y => f x - f y, Finset.sum_insert (by simp [hpq, hpr]),
    Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
  ring

/-- The estimate at the vertices of a component. -/
theorem fiveFun_estimate (hfin : ∀ x, (G.neighborSet x).Finite) {K : Set X} (hKU : K ⊆ U) {b a₁ a₂ c₁ c₂ y : X}
    (h : IsFive G K b a₁ a₂ c₁ c₂ y) (hy : y ∉ U) {x : X} (hx : x ∈ K) :
    lap G (fiveFun G U) x ≤ lam * fiveFun G U x := by
  obtain ⟨ha, hbc₁, hbc₂, hc⟩ := h.nodup
  have hm : ∀ z ∈ ({b, a₁, a₂, c₁, c₂} : Set X), z ∈ U := fun z hz => hKU (h.eq ▸ hz)
  have hb : b ∈ U := hm b (by simp)
  have ha₁ : a₁ ∈ U := hm a₁ (by simp)
  have ha₂ : a₂ ∈ U := hm a₂ (by simp)
  have hc₁ : c₁ ∈ U := hm c₁ (by simp)
  have hc₂ : c₂ ∈ U := hm c₂ (by simp)
  have eb : ∀ z, G.Adj b z ↔ z = a₁ ∨ z = a₂ ∨ z = y := fun z => by
    rw [← SimpleGraph.mem_neighborSet, h.nb_b]; rfl
  have ea₁ : ∀ z, G.Adj a₁ z ↔ z = b ∨ z = c₁ ∨ z = c₂ := fun z => by
    rw [← SimpleGraph.mem_neighborSet, h.nb_a₁]; rfl
  have ea₂ : ∀ z, G.Adj a₂ z ↔ z = b ∨ z = c₁ ∨ z = c₂ := fun z => by
    rw [← SimpleGraph.mem_neighborSet, h.nb_a₂]; rfl
  have ec₁ : ∀ z, G.Adj c₁ z ↔ z = a₁ ∨ z = a₂ ∨ z = c₂ := fun z => by
    rw [← SimpleGraph.mem_neighborSet, h.nb_c₁]; rfl
  have ec₂ : ∀ z, G.Adj c₂ z ↔ z = a₁ ∨ z = a₂ ∨ z = c₁ := fun z => by
    rw [← SimpleGraph.mem_neighborSet, h.nb_c₂]; rfl
  -- only `b` has a neighbor outside `U`
  have o_b : ∃ z, G.Adj b z ∧ z ∉ U := ⟨y, (eb y).2 (.inr (.inr rfl)), hy⟩
  have o_a₁ : ¬∃ z, G.Adj a₁ z ∧ z ∉ U := by
    rintro ⟨z, e, hz⟩; rcases (ea₁ z).1 e with rfl | rfl | rfl <;> exact hz (by assumption)
  have o_a₂ : ¬∃ z, G.Adj a₂ z ∧ z ∉ U := by
    rintro ⟨z, e, hz⟩; rcases (ea₂ z).1 e with rfl | rfl | rfl <;> exact hz (by assumption)
  have o_c₁ : ¬∃ z, G.Adj c₁ z ∧ z ∉ U := by
    rintro ⟨z, e, hz⟩; rcases (ec₁ z).1 e with rfl | rfl | rfl <;> exact hz (by assumption)
  have o_c₂ : ¬∃ z, G.Adj c₂ z ∧ z ∉ U := by
    rintro ⟨z, e, hz⟩; rcases (ec₂ z).1 e with rfl | rfl | rfl <;> exact hz (by assumption)
  -- the values
  have fb : fiveFun G U b = v := by rw [fiveFun, ite_eq_left hb, ite_eq_left o_b]
  have fa₁ : fiveFun G U a₁ = w := by
    rw [fiveFun, ite_eq_left ha₁, ite_eq_right o_a₁, ite_eq_left ⟨b, (ea₁ b).2 (.inl rfl), hb, o_b⟩]
  have fa₂ : fiveFun G U a₂ = w := by
    rw [fiveFun, ite_eq_left ha₂, ite_eq_right o_a₂, ite_eq_left ⟨b, (ea₂ b).2 (.inl rfl), hb, o_b⟩]
  have fc₁ : fiveFun G U c₁ = 1 := by
    rw [fiveFun, ite_eq_left hc₁, ite_eq_right o_c₁, ite_eq_right]
    rintro ⟨z, e, -, h1⟩; rcases (ec₁ z).1 e with rfl | rfl | rfl
    · exact o_a₁ h1
    · exact o_a₂ h1
    · exact o_c₂ h1
  have fc₂ : fiveFun G U c₂ = 1 := by
    rw [fiveFun, ite_eq_left hc₂, ite_eq_right o_c₂, ite_eq_right]
    rintro ⟨z, e, -, h1⟩; rcases (ec₂ z).1 e with rfl | rfl | rfl
    · exact o_a₁ h1
    · exact o_a₂ h1
    · exact o_c₁ h1
  have fy : fiveFun G U y = v * t := by rw [fiveFun, ite_eq_right hy]
  have hya₁ : a₁ ≠ y := fun h' => hy (h' ▸ ha₁)
  have hya₂ : a₂ ≠ y := fun h' => hy (h' ▸ ha₂)
  have hac : ∀ {a c : X}, fiveFun G U c = 1 → fiveFun G U a = w → a ≠ c := fun h2 h3 h4 => by
    rw [h4, h2] at h3; exact absurd h3 w_lt_one.ne'
  have := eq_interior
  have := eq_middle
  have := boundary_lt
  rw [h.eq] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [lap_three hfin _ h.nb_b ha hya₁ hya₂, fb, fa₁, fa₂, fy]; nlinarith
  · rw [lap_three hfin _ h.nb_a₁ hbc₁ hbc₂ hc, fb, fa₁, fc₁, fc₂]; linarith
  · rw [lap_three hfin _ h.nb_a₂ hbc₁ hbc₂ hc, fb, fa₂, fc₁, fc₂]; linarith
  · rw [lap_three hfin _ h.nb_c₁ ha (hac fc₂ fa₁) (hac fc₂ fa₂), fa₁, fa₂, fc₁, fc₂]; linarith
  · rw [lap_three hfin _ h.nb_c₂ ha (hac fc₁ fa₁) (hac fc₁ fa₂), fa₁, fa₂, fc₁, fc₂]; linarith

theorem fiveFun_bounds {x : X} (hx : x ∈ U) : v ≤ fiveFun G U x ∧ fiveFun G U x ≤ 1 := by
  have h1 := v_lt_w
  have h2 := w_lt_one
  rw [fiveFun, ite_eq_left hx]
  split_ifs
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨h1.le, h2.le⟩
  · exact ⟨by linarith, le_rfl⟩

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X]

theorem measurable_fiveFun (hG : R.IsGraph G) (hU : MeasurableSet U) : Measurable (fiveFun G U) := by
  classical
  have h1 : Measurable fun x => ∃ y, G.Adj x y ∧ y ∉ U := by
    have h : (fun x => ∃ y, G.Adj x y ∧ y ∉ U) = fun x => ∃ y, R.r x y ∧ (G.Adj x y ∧ y ∉ U) := by
      funext x; exact propext ⟨fun ⟨y, e, hy⟩ => ⟨y, hG.rel e, e, hy⟩, fun ⟨y, _, h⟩ => ⟨y, h⟩⟩
    rw [h]
    exact R.measurable_exists measurable_id (hG.measurable.and (hU.mem.comp measurable_snd).not)
  have h2 : Measurable fun x => ∃ b, G.Adj x b ∧ b ∈ U ∧ ∃ y, G.Adj b y ∧ y ∉ U := by
    have h : (fun x => ∃ b, G.Adj x b ∧ b ∈ U ∧ ∃ y, G.Adj b y ∧ y ∉ U) = fun x => ∃ b, R.r x b ∧ (G.Adj x b ∧ b ∈ U ∧ ∃ y, G.Adj b y ∧ y ∉ U) := by
      funext x; exact propext ⟨fun ⟨y, e, hy⟩ => ⟨y, hG.rel e, e, hy⟩, fun ⟨y, _, h⟩ => ⟨y, h⟩⟩
    rw [h]
    exact R.measurable_exists measurable_id (hG.measurable.and ((hU.mem.comp measurable_snd).and (h1.comp measurable_snd)))
  exact Measurable.ite hU (Measurable.ite h1.setOf measurable_const (Measurable.ite h2.setOf measurable_const measurable_const)) measurable_const

omit [MeasurableEq X] in
/-- **Five vertices.** If the odd components of `G - A` with five vertices and one outgoing edge have positive measure, then
`m₀ ≤ 132561 / 1708750`. -/
theorem lowest_le_of_five [StandardBorelSpace X] [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = 3)
    (h0 : ∀ x, μ {x} = 0) {A : Set X} (hA : MeasurableSet A) (hpos : 0 < μ.real (⋃₀ oddType G A 5 1)) : lowest μ G ≤ lam := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  have h1 := gap_le_of_test (v := v) (t := t) (C := 1 / 5) hG (by norm_num) hreg (lowest_nonneg hG hreg) (spectralGap_lowest hG hreg)
    v_pos (v_lt_w.trans w_lt_one).le t_pos t_lt_one (by norm_num) (by push_cast; linarith [two_mul_sq_lt]) ?_
  · refine h1.trans (le_of_eq ?_)
    rw [lam_eq]; push_cast; ring
  · intro ε hε
    have hfam : R.IsFam (oddType G A 5 1) :=
      isFam_of_subset hG hA (oddType_subset.trans oddComps_subset) (measurableSet_oddType hG hA)
    obtain ⟨𝒥, h2, h3, h4, h5⟩ := hfam.exists_small hφ.injective hφ.measurable h0 hpos hε
    set U := ⋃₀ 𝒥 with hUdef
    have hU := h3.measurableSet_sUnion
    have hUA : ∀ x ∈ U, x ∉ A := fun x hx => notMem_of_mem_sUnion (h2.trans oddType_subset) hx
    have hest : ∀ x ∈ U, lap G (fiveFun G U) x ≤ lam * fiveFun G U x := by
      rintro x ⟨K, hK, hx⟩
      obtain ⟨b, a₁, a₂, c₁, c₂, y, h6⟩ := exists_five (G := G) (fun x => hreg x) (h2 hK).2.1 (h2 hK).2.2
      have hbK : b ∈ K := by rw [h6.eq]; exact .inl rfl
      have hby : G.Adj b y := by
        have : y ∈ G.neighborSet b := by rw [h6.nb_b]; exact .inr (.inr rfl)
        exact this
      exact fiveFun_estimate hG.finite (subset_sUnion_of_mem hK) h6
        (fun hy => hUA y hy (mem_of_leaves (oddType_subset (h2 hK)) hbK hby h6.notMem)) hx
    have hm := measurable_fiveFun hG hU
    have hb : ∀ x, |fiveFun G U x| ≤ 1 := fun x => by
      have hv := v_pos
      by_cases hx : x ∈ U
      · obtain ⟨h7, h8⟩ := fiveFun_bounds (G := G) hx
        rw [abs_of_nonneg (by linarith)]; exact h8
      · rw [fiveFun, ite_eq_right hx, abs_of_nonneg (mul_pos v_pos t_pos).le]
        exact (mul_le_of_le_one_right hv.le t_lt_one.le).trans (v_lt_w.trans w_lt_one).le
    refine ⟨U, fiveFun G U, ⟨hU, hm, fun x hx => fiveFun_bounds hx, fun x hx => by rw [fiveFun, ite_eq_right hx], ?_, ?_, ?_⟩, h4, h5⟩
    · exact fun x hx y hy e => by rw [fiveFun, ite_eq_left hx, ite_eq_left ⟨y, e, hy⟩]
    · have h7 := cut_sUnion_le hG hφ.injective hφ.measurable h3 h2 (by norm_num)
      norm_num at h7 ⊢; exact h7
    · have h7 : MemLp (fiveFun G U) 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
      have h8 : MemLp (lap G (fiveFun G U)) 2 μ := MemLp.of_bound (measurable_lap hG hm).aestronglyMeasurable ((3 : ℕ) * (2 * 1))
        (Filter.Eventually.of_forall (abs_lap_le hG.finite hreg hb))
      rw [← integral_const_mul]
      refine setIntegral_mono_on (h8.integrable_mul h7).integrableOn (h7.integrable_sq.const_mul _).integrableOn hU fun x hx => ?_
      have h9 := mul_le_mul_of_nonneg_right (hest x hx) (v_pos.le.trans (fiveFun_bounds (G := G) hx).1)
      refine h9.trans (le_of_eq ?_)
      rw [lam_eq]; push_cast; ring

end Paper10
