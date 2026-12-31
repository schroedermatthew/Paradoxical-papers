import Paper11.Extension
import Paper11.StarBalance
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Paper 11: the measure on the new vertex space (Sections 2.2, 11.3 and 12)

The mass of the clopen sets extends to a finite Borel measure. Every edge preserves this measure. The closed set `L = F × Z` in the centers on side `0` has positive measure.
-/

namespace Paper11

open Set Function Topology MeasureTheory Paper3 PartialForests BlockTreeSpec Charges
open scoped ENNReal

section Closed

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

/-- Between a closed set and an open set that contains it there is a clopen set. -/
theorem exists_clopen_between {A O : Set X} (hA : IsClosed A) (hO : IsOpen O) (h : A ⊆ O) : ∃ W, IsClopen W ∧ A ⊆ W ∧ W ⊆ O := by
  have h1 : ∀ x : A, ∃ V, IsClopen V ∧ x.1 ∈ V ∧ V ⊆ O := fun x => by
    obtain ⟨V, h2, h3, h4⟩ := exists_isClopen_mem_of_isOpen hO (h x.2)
    exact ⟨V, h2, h3, h4⟩
  choose V hV hxV hVO using h1
  obtain ⟨s, hs⟩ := hA.isCompact.elim_finite_subcover V (fun x => (hV x).2) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV _⟩
  exact ⟨⋃ x ∈ s, V x, s.finite_toSet.isClopen_biUnion fun x _ => hV x, hs, iUnion₂_subset fun x _ => hVO x⟩

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Clopen neighborhoods of a closed set** approximate its measure. -/
theorem exists_clopen_near (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : IsClosed A) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ W, IsClopen W ∧ A ⊆ W ∧ μ (W \ A) < ε := by
  have : TopologicalSpace.MetrizableSpace X := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨O, hAO, hO, h1⟩ := A.exists_isOpen_lt_add (measure_ne_top μ A) hε
  obtain ⟨W, hW, hAW, hWO⟩ := exists_clopen_between hA hO hAO
  refine ⟨W, hW, hAW, ?_⟩
  rw [measure_sdiff hAW hA.measurableSet.nullMeasurableSet (measure_ne_top μ A)]
  exact ENNReal.sub_lt_of_lt_add (measure_mono hAW) (by rw [add_comm]; exact (measure_mono hWO).trans_lt h1)

/-- A closed set has measure at least `c` when all its clopen neighborhoods have measure at least `c`. -/
theorem le_measure_of_clopen (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : IsClosed A) {c : ℝ≥0∞} (h : ∀ W, IsClopen W → A ⊆ W → c ≤ μ W) : c ≤ μ A := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨W, hW, hAW, h1⟩ := exists_clopen_near μ hA (ENNReal.coe_ne_zero.2 hε.ne')
  calc c ≤ μ W := h W hW hAW
    _ ≤ μ A + μ (W \ A) := by rw [← measure_union disjoint_sdiff_right (hW.1.measurableSet.diff hA.measurableSet), union_sdiff_cancel hAW]
    _ ≤ _ := by gcongr

end Closed

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

instance : MeasurableSpace X.V := borel X.V
instance : BorelSpace X.V := ⟨rfl⟩

theorem massV_nonneg {U : Set X.V} (hU : IsClopen U) : 0 ≤ X.massV U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [Charge.empty]
  · exact (X.massV_pos hU hne).le

theorem exists_vol : ∃ μ : Measure X.V, IsFiniteMeasure μ ∧ ∀ U, IsClopen U → μ U = ENNReal.ofReal (X.massV U : ℝ) :=
  exists_measure (X.massV.map (X.K.subtype : X.K →+ ℝ)) fun _ hU => X.massV_nonneg hU

/-- **The measure** `ν` on the new vertex space. -/
noncomputable def vol : Measure X.V := X.exists_vol.choose

instance : IsFiniteMeasure X.vol := X.exists_vol.choose_spec.1

theorem vol_clopen {U : Set X.V} (hU : IsClopen U) : X.vol U = ENNReal.ofReal (X.massV U : ℝ) := X.exists_vol.choose_spec.2 U hU

theorem vol_val (r : X.K) {U : Set X.V} (hU : IsClopen U) : X.vol U = ENNReal.ofReal ((X.val r U).1 : ℝ) := by
  rw [X.vol_clopen hU, (X.val_fst r hU).1]; rfl

variable (θ : X.Choices)

/-- **Every edge preserves the measure** on its domain. -/
theorem measurePreserving_t (i : Names p) : MeasurePreserving ((X.sys θ).t i) (X.vol.restrict ((X.sys θ).act i)) (X.vol.restrict ((X.sys θ).act i)) := by
  have hcont := (X.top_sys θ).cont i
  have hact := (X.top_sys θ).clopen i
  refine ⟨hcont.measurable, map_eq_of_clopen hcont fun U hU => ?_⟩
  rw [Measure.restrict_apply (hU.preimage hcont).1.measurableSet, Measure.restrict_apply hU.1.measurableSet]
  have h1 : (X.sys θ).t i ⁻¹' U ∩ (X.sys θ).act i = (X.sys θ).t i ⁻¹' (U ∩ (X.sys θ).act i) := by
    ext v
    exact ⟨fun h => ⟨h.1, Sys.t_mem h.2⟩, fun h => ⟨h.1, Sys.t_mem_iff.1 h.2⟩⟩
  have h2 := X.preserves_massV θ i (U ∩ (X.sys θ).act i) inter_subset_right (hU.inter hact)
  rw [h1, X.vol_clopen ((hU.inter hact).preimage hcont), X.vol_clopen (hU.inter hact), h2]

/-! ### The set `L` -/

/-- The embedding of `L = F × Z` into the centers on side `0`. -/
def inL (v : X.F × Cube) : X.V := X.ce false ⟨X.flag v, X.flag_mem v⟩

theorem continuous_inL : Continuous X.inL := (X.emb_ce false).cont.comp (X.continuous_flag.subtype_mk _)

theorem inL_injective : Injective X.inL := fun v v' h => by
  have h1 : X.flag v = X.flag v' := congrArg Subtype.val ((X.emb_ce false).inj h)
  exact Prod.ext (Subtype.ext (congrArg (fun c : X.Cell => c.1.2) h1)) (congrArg (fun c : X.Cell => c.2) h1)

/-- The set `L`, as a part of the centers on side `0`. -/
def LV : Set X.V := range X.inL

theorem isClosed_LV : IsClosed X.LV := isCompact_range X.continuous_inL |>.isClosed

theorem LV_subset : X.LV ⊆ range (X.ce false) := by rintro _ ⟨v, rfl⟩; exact ⟨_, rfl⟩

/-- **The set `L` has positive measure.** -/
theorem vol_LV_pos : 0 < X.vol X.LV := by
  have hb : (0 : ℝ) < bracket p.d := by have h := X.S.bracket_pos'; exact_mod_cast h
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos hb X.δ_pos)) (le_measure_of_clopen X.vol X.isClosed_LV fun W hW hLW => ?_)
  -- the points of the layer whose whole fiber lies in the neighborhood
  let U : Set X.Cell := Subtype.val '' (X.ce false ⁻¹' W)
  have hU : IsClopen U := (X.emb_val false).isClopen_image (hW.preimage (X.emb_ce false).cont)
  have hUs : U ⊆ X.arm false 0 := by rintro _ ⟨c, -, rfl⟩; exact c.2
  let A : Set X.S.B.P := {x | {ω | ((X.lay 0, x), ω) ∈ U} = univ}
  have hA : IsClopen A := ((locallyConstant_section hU).comp_continuous (Continuous.prodMk_right (X.lay 0))).isClopen_fiber univ
  have hFA : X.F ⊆ A := fun x hx => eq_univ_of_forall fun ω => ⟨⟨_, X.flag_mem (⟨x, hx⟩, ω)⟩, hLW ⟨(⟨x, hx⟩, ω), rfl⟩, rfl⟩
  let B : Set (Fin (X.S.L + 1) × X.S.B.P) := Prod.mk (X.lay 0) '' A
  have hB : IsClopen B := by
    have h1 : B = ({X.lay 0} : Set (Fin (X.S.L + 1))) ×ˢ A := by ext ⟨l, x⟩; simp [B, eq_comm, and_comm]
    rw [h1]; exact (isClopen_discrete _).prod hA
  have hBU : B ×ˢ univ ⊆ U := by
    rintro ⟨_, ω⟩ ⟨⟨x, hx, rfl⟩, -⟩
    exact eq_univ_iff_forall.1 hx ω
  have hsub : X.cs false (B ×ˢ univ) ⊆ W := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c', hc', h⟩ := hBU hc
    exact Subtype.ext h ▸ hc'
  refine le_trans ?_ (measure_mono hsub)
  have hcl : IsClopen (B ×ˢ (univ : Set Cube)) := hB.prod isClopen_univ
  rw [X.vol_val 0 (X.isClopen_cs false hcl), val_cs, inter_eq_right.2 (hBU.trans hUs)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (X.cellVal (X.sideMul false 0) (B ×ˢ univ)).1 = (bracket p.d : X.K) * X.S.B.ν A := by
    classical
    rw [cellVal, X.withCube_rect _ _ hB, Frame.kkPair_layer, NewCoord.ρ, X.N.κ_univ]
    exact mul_one _
  rw [h2, Subfield.coe_mul]
  have h3 := X.F_mass A hA hFA
  have h4 : ((bracket p.d : X.K) : ℝ) = (bracket p.d : ℝ) := by push_cast; rfl
  rw [h4]
  exact mul_le_mul_of_nonneg_left h3 hb.le

end Star

end Paper11
