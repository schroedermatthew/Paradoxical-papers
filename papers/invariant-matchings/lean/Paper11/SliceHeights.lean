import Paper11.LemmaEighteen
import Paper11.Midpoints
import Paper11.StarMeasure
import Paper11.StarTheta

/-!
# Paper 11: heights on the slices (Section 11.3, steps 1 and 2)

A linear functional `λ` on the second charge group integrates over a part of `L`. On a set that is a union of rectangles over the cells of a partition of the new coordinate the law of a
height function of the slices is a mixture of translates of the midpoint law, and its mean is computed by `λ`.
-/

namespace Paper11

open Set Function Topology MeasureTheory Paper3 PartialForests BlockTreeSpec Charges Word
open scoped ENNReal

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-! ### The functional `λ` -/

/-- The measure of the part of `L` in `U`, as a charge on `F × Z`. -/
noncomputable def lamCharge (U : Set X.V) : Charge (X.F × Cube) ℝ where
  toFun A := ((X.vol.restrict U) (X.inL '' A)).toReal
  union' A B _ hB hd := by
    have h1 : MeasurableSet (X.inL '' B) := ((hB.1.isCompact.image X.continuous_inL).isClosed).measurableSet
    rw [image_union, measure_union ((disjoint_image_iff X.inL_injective).2 hd) h1, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- The values of an element of the second charge group as real numbers. -/
def reFun (v : LocallyConstant (X.F × Cube) X.K) : X.F × Cube → ℝ := fun q => (v q : ℝ)

theorem reFun_lc (v : LocallyConstant (X.F × Cube) X.K) : IsLocallyConstant (X.reFun v) := v.isLocallyConstant.comp fun r : X.K => (r : ℝ)

/-- **The functional** `λ(v) = ∫_{L ∩ U} v dν` on the second charge group. The function `v` is locally constant, so the integral is a finite sum. -/
noncomputable def lam (U : Set X.V) : LocallyConstant (X.F × Cube) X.K →+ ℝ where
  toFun v := (X.lamCharge U).int AddMonoidHom.mul (X.reFun v)
  map_zero' := (congrArg _ (funext fun _ => rfl)).trans ((X.lamCharge U).int_zero AddMonoidHom.mul)
  map_add' v v' := (congrArg _ (funext fun _ => rfl)).trans ((X.lamCharge U).int_add AddMonoidHom.mul (X.reFun_lc v) (X.reFun_lc v'))

theorem lam_smul (U : Set X.V) (r : X.K) (v : LocallyConstant (X.F × Cube) X.K) : X.lam U (r • v) = (r : ℝ) * X.lam U v := by
  obtain ⟨k, P, b, h1, -, h2, h3, h4, -⟩ := (X.reFun_lc v).exists_levels
  change (X.lamCharge U).int AddMonoidHom.mul (X.reFun (r • v)) = _ * (X.lamCharge U).int AddMonoidHom.mul (X.reFun v)
  rw [(X.lamCharge U).int_eq_sum _ (X.reFun (r • v)) P h1 h2 h3 (fun i => (r : ℝ) * b i) fun i x hx => by rw [← h4 i x hx]; rfl,
    (X.lamCharge U).int_eq_sum _ (X.reFun v) P h1 h2 h3 b h4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem lam_sum (U : Set X.V) {ι : Type*} (s : Finset ι) (a : ι → X.K) (v : ι → LocallyConstant (X.F × Cube) X.K) :
    X.lam U (∑ i ∈ s, a i • v i) = ∑ i ∈ s, (a i : ℝ) * X.lam U (v i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => X.lam_smul U _ _

/-- The value of `λ` at the charge `Δ` of a set of centers. -/
theorem lam_mark (U : Set X.V) {W : Set X.Cell} (hW : IsClopen W) : X.lam U (X.mark W).2 = (X.vol (X.cs false W ∩ X.LV ∩ U)).toReal := by
  classical
  have h1 : IsClopen (X.flag ⁻¹' W) := hW.preimage X.continuous_flag
  have h2 : X.reFun (X.mark W).2 = fun v => if v ∈ X.flag ⁻¹' W then (1 : ℝ) else 0 := funext fun v => by
    change (((X.mark W).2 v : X.K) : ℝ) = _
    rw [X.mark_apply hW]
    by_cases h : X.flag v ∈ W
    · rw [ite_eq_left h]; exact (ite_eq_left h).symm
    · rw [ite_eq_right h]; exact (ite_eq_right h).symm
  have h3 : X.inL '' (X.flag ⁻¹' W) = X.cs false W ∩ X.LV := by
    ext v
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨_, hv, rfl⟩, v, rfl⟩
    · rintro ⟨⟨c, hc, h⟩, v, rfl⟩
      obtain rfl := (X.emb_ce false).inj h
      exact ⟨v, hc, rfl⟩
  change (X.lamCharge U).int AddMonoidHom.mul (X.reFun (X.mark W).2) = _
  rw [h2, Charge.int_indicator _ _ h1]
  change ((X.vol.restrict U) (X.inL '' (X.flag ⁻¹' W))).toReal * 1 = _
  rw [mul_one, h3, Measure.restrict_apply ((X.isClopen_cs false hW).1.inter X.isClosed_LV).measurableSet]

/-! ### Sets over the cells of a partition of the new coordinate -/

/-- The new coordinate of a vertex. -/
def newC : X.V → Cube
  | ⟨none, y⟩ => y.2
  | ⟨some _, c⟩ => c.1.2

theorem continuous_newC : Continuous X.newC := continuous_sigma fun a => by
  match a with
  | none => exact continuous_snd
  | some e => exact continuous_snd.comp continuous_subtypeVal

/-- A set of vertices which consists of rectangles over the cells of level `m`. The number `a w` is the mass of the first side of the rectangle over the cell `w`. -/
structure Even {m : ℕ} (U : Set X.V) (a : Word m → X.K) : Prop where
  clopen : IsClopen U
  nonneg : ∀ w, 0 ≤ a w
  mass : ∀ w, ∀ C ⊆ cyl w, IsClopen C → (X.val 0 (U ∩ X.newC ⁻¹' C)).1 = a w * X.N.ρ C
  theta : (X.val 0 U).2.2 = ∑ w, a w • X.N.θ (cyl w)

/-- A point of a cell. -/
noncomputable def rep {m : ℕ} (w : Word m) : Cube := (exists_pre w).choose

omit X in
theorem pre_rep {m : ℕ} (w : Word m) : pre m (rep w) = w := (exists_pre w).choose_spec

/-- The first side of the rectangle over a cell. -/
def sec (U : Set X.Cell) {m : ℕ} (w : Word m) : Set (Fin (X.S.L + 1) × X.S.B.P) := {x | (x, rep w) ∈ U}

theorem isClopen_sec {U : Set X.Cell} (hU : IsClopen U) {m : ℕ} (w : Word m) : IsClopen (X.sec U w) := hU.preimage (Continuous.prodMk_left _)

theorem inter_cell {U : Set X.Cell} {m : ℕ} (hr : ∀ x, Resolves m {ω | (x, ω) ∈ U}) (w : Word m) {C : Set Cube} (hC : C ⊆ cyl w) :
    U ∩ univ ×ˢ C = X.sec U w ×ˢ C := by
  ext ⟨x, ω⟩
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨(hr x ω (rep w) (Eq.trans (hC h2) (pre_rep w).symm)).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hr x ω (rep w) (Eq.trans (hC h2) (pre_rep w).symm)).2 h1, mem_univ _, h2⟩

/-- A clopen set of points of the layers that is resolved by the words of length `m` consists of rectangles over the cells. -/
theorem cell_even {U : Set X.Cell} (hU : IsClopen U) {m : ℕ} (hr : ∀ x, Resolves m {ω | (x, ω) ∈ U}) :
    (∀ w : Word m, 0 ≤ (X.S.kkPair (X.sec U w)).1) ∧ (∀ w : Word m, ∀ C ⊆ cyl w, IsClopen C → (X.cellVal 0 (U ∩ univ ×ˢ C)).1 = (X.S.kkPair (X.sec U w)).1 * X.N.ρ C) ∧
      (X.cellVal 0 U).2.2 = ∑ w : Word m, (X.S.kkPair (X.sec U w)).1 • X.N.θ (cyl w) := by
  refine ⟨fun w => X.S.fillsOn_kkPair.nonneg (subset_univ _) (X.isClopen_sec hU w), fun w C hC _ => ?_, ?_⟩
  · rw [X.inter_cell hr w hC, X.cellVal_fst _ (X.isClopen_sec hU w)]
  · have h1 : U = ⋃ w : Word m, X.sec U w ×ˢ cyl w := by
      ext ⟨x, ω⟩
      rw [mem_iUnion]
      constructor
      · intro h
        refine ⟨pre m ω, ?_⟩
        rw [← X.inter_cell hr (pre m ω) Subset.rfl]
        exact ⟨h, mem_univ _, rfl⟩
      · rintro ⟨w, h⟩
        rw [← X.inter_cell hr w Subset.rfl] at h
        exact h.1
    have h2 : X.cellVal 0 U = ∑ w : Word m, X.cellVal 0 (X.sec U w ×ˢ cyl w) := by
      conv_lhs => rw [h1]
      refine (X.cellVal 0).iUnion _ (fun w => (X.isClopen_sec hU w).prod (isClopen_cyl w)) fun w w' h => disjoint_left.2 fun v hv hv' => ?_
      exact disjoint_left.1 (cyl_disjoint h) hv.2 hv'.2
    rw [h2, Prod.snd_sum, Prod.snd_sum]
    exact Finset.sum_congr rfl fun w _ => X.cellVal_theta (X.isClopen_sec hU w) _

/-- The centers over such a set. -/
theorem even_cs (e : Bool) {U : Set X.Cell} (hU : IsClopen U) (hs : U ⊆ X.arm e 0) {m : ℕ} (hr : ∀ x, Resolves m {ω | (x, ω) ∈ U}) :
    X.Even (X.cs e U) fun w : Word m => (X.S.kkPair (X.sec U w)).1 := by
  obtain ⟨h1, h2, h3⟩ := X.cell_even hU hr
  have h4 : X.sideMul e 0 = 0 := by cases e <;> rfl
  refine ⟨X.isClopen_cs e hU, h1, fun w C hC hCc => ?_, ?_⟩
  · have h5 : X.cs e U ∩ X.newC ⁻¹' C = X.cs e (U ∩ univ ×ˢ C) := by
      ext v
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, h⟩; exact ⟨c, ⟨hc, mem_univ _, h⟩, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc.1, rfl⟩, hc.2.2⟩
    rw [h5, val_cs, h4, inter_eq_right.2 (inter_subset_left.trans hs), h2 w C hC hCc]
  · rw [val_cs, h4, inter_eq_right.2 hs, h3]

/-- The ends of arms over such a set. -/
theorem even_la (e : Bool) {U : Set X.Cell} (hU : IsClopen U) {m : ℕ} (hr : ∀ x, Resolves m {ω | (x, ω) ∈ U}) :
    X.Even (X.la e '' U) fun w : Word m => (X.S.kkPair (X.sec U w)).1 := by
  obtain ⟨h1, h2, h3⟩ := X.cell_even hU hr
  refine ⟨(X.emb_la e).isClopen_image hU, h1, fun w C hC hCc => ?_, ?_⟩
  · have h5 : X.la e '' U ∩ X.newC ⁻¹' C = X.la e '' (U ∩ univ ×ˢ C) := by
      ext v
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, h⟩; exact ⟨c, ⟨hc, mem_univ _, h⟩, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc.1, rfl⟩, hc.2.2⟩
    rw [h5, X.val_la 0 e (hU.inter (isClopen_univ.prod hCc)), h2 w C hC hCc]
  · rw [X.val_la 0 e hU, h3]

variable {X} in
/-- The mass is the sum over the cells. -/
theorem Even.total {m : ℕ} {U : Set X.V} {a : Word m → X.K} (h : X.Even U a) : (X.val 0 U).1 = ∑ w, a w * X.N.ρ (cyl w) := by
  have h1 := (X.val 0).sum_inter (fun w : Word m => X.newC ⁻¹' cyl w) (fun w => (isClopen_cyl w).preimage X.continuous_newC) (fun w w' hw => (cyl_disjoint hw).preimage _) h.clopen
    fun v _ => mem_iUnion.2 ⟨pre m (X.newC v), rfl⟩
  rw [h1, Prod.fst_sum]
  exact Finset.sum_congr rfl fun w _ => h.mass w _ Subset.rfl (isClopen_cyl w)

/-! ### The height function -/

/-- **A height function on the new coordinate.** The cells are cut into `M` parts of equal mass, and the heights are a number `s w` of the cell plus the successive midpoints. -/
theorem exists_height {m : ℕ} (s : Word m → ℝ) (N : ℝ) {M : ℕ} (hM : 0 < M) : ∃ (H : Cube → ℝ) (Q : Word m → Fin M → Set Cube), IsLocallyConstant H ∧
    (∀ w i, IsClopen (Q w i)) ∧ (∀ w, Pairwise (Disjoint on Q w)) ∧ (∀ w, ⋃ i, Q w i = cyl w) ∧ (∀ w i, X.N.ρ (Q w i) = X.N.ρ (cyl w) / M) ∧
      ∀ w i, ∀ ω ∈ Q w i, H ω = mid N M i + s w := by
  classical
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hM' : (0 : X.K) < ((M + 1 : ℕ) : X.K) := Nat.cast_pos.2 hM
  have h1 : ∀ w : Word m, ∃ Q : Fin (M + 1) → Set Cube, (∀ i, IsClopen (Q i)) ∧ (∀ i, (Q i).Nonempty) ∧ Pairwise (Disjoint on Q) ∧ ⋃ i, Q i = cyl w ∧
      ∀ i, X.N.κ (Q i) = (X.N.ρ (cyl w) / ((M + 1 : ℕ) : X.K), if i = 0 then (X.N.κ (cyl w)).2 else 0) := fun w => by
    refine X.N.fills.split _ (fun i => div_pos (X.N.fills.pos _ (subset_univ _) (isClopen_cyl w) (cyl_nonempty w)) hM') (subset_univ _) (isClopen_cyl w) (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
      change ∑ _ : Fin (M + 1), X.N.ρ (cyl w) / ((M + 1 : ℕ) : X.K) = X.N.ρ (cyl w)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hM'.ne']
    · rw [Prod.snd_sum]
      change ∑ i : Fin (M + 1), (if i = 0 then (X.N.κ (cyl w)).2 else 0) = _
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (M + 1)), ite_eq_left (Finset.mem_univ _)]
  choose Q hQ _ hQd hQu hQv using h1
  -- the function
  have h2 : ∀ ω, ∃ i, ω ∈ Q (pre m ω) i := fun ω => mem_iUnion.1 (by rw [hQu]; rfl)
  choose i hi using h2
  have h3 : ∀ w j, ∀ ω ∈ Q w j, pre m ω = w ∧ i ω = j := fun w j ω hω => by
    have h4 : ω ∈ cyl w := by rw [← hQu w]; exact mem_iUnion.2 ⟨j, hω⟩
    have h5 : pre m ω = w := h4
    refine ⟨h5, by_contra fun hne => disjoint_left.1 (hQd w hne) ?_ hω⟩
    have h6 := hi ω
    rwa [h5] at h6
  have h4 : ∀ w j, ∀ ω ∈ Q w j, mid N (M + 1) (i ω) + s (pre m ω) = mid N (M + 1) j + s w := fun w j ω hω => by rw [(h3 w j ω hω).1, (h3 w j ω hω).2]
  refine ⟨fun ω => mid N (M + 1) (i ω) + s (pre m ω), Q, ?_, hQ, hQd, hQu, fun w j => congrArg Prod.fst (hQv w j), h4⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro ω
  filter_upwards [(hQ (pre m ω) (i ω)).2.mem_nhds (hi ω)] with ω' hω'
  rw [h4 _ _ ω' hω']

variable {X} in
/-- **The law of the heights** on a union of rectangles is a mixture of translates of the midpoint law (Section 11.3, step 2). -/
theorem Even.heights {m : ℕ} {U : Set X.V} {a : Word m → X.K} (h : X.Even U a) (hU : U.Nonempty) {s : Word m → ℝ} {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 0 < M) {H : Cube → ℝ}
    {Q : Word m → Fin M → Set Cube} (hH : IsLocallyConstant H) (hQ : ∀ w i, IsClopen (Q w i)) (hQd : ∀ w, Pairwise (Disjoint on Q w)) (hQu : ∀ w, ⋃ i, Q w i = cyl w)
    (hQv : ∀ w i, X.N.ρ (Q w i) = X.N.ρ (cyl w) / M) (hx : ∀ w i, ∀ ω ∈ Q w i, H ω = mid N M i + s w) (t : ℝ) :
    heightLaw X.vol U (fun v => H (X.newC v) + t) = mix (fun w => ((a w * X.N.ρ (cyl w) / (X.val 0 U).1 : X.K) : ℝ)) (fun w => s w + t) (mids N M) := by
  have h0 : 0 < (X.val 0 U).1 := (X.fillsOn_val 0).pos U (subset_univ _) h.clopen hU
  have hρ : ∀ w : Word m, 0 ≤ X.N.ρ (cyl w) := fun w => X.N.fills.nonneg (subset_univ _) (isClopen_cyl w)
  have hw : ∀ w : Word m, (0 : ℝ) ≤ ((a w * X.N.ρ (cyl w) / (X.val 0 U).1 : X.K) : ℝ) := fun w => by
    have h1 : 0 ≤ a w * X.N.ρ (cyl w) / (X.val 0 U).1 := div_nonneg (mul_nonneg (h.nonneg w) (hρ w)) h0.le
    exact h1
  have hQs : ∀ w i, Q w i ⊆ cyl w := fun w i => hQu w ▸ subset_iUnion (Q w) i
  rw [mix_mids hw hN hM]
  refine (heightLaw_eq (vol := X.vol) (κ := X.val 0) (fun W hW => X.vol_val 0 hW) h.clopen h0 (A := fun v : Word m × Fin M => U ∩ X.newC ⁻¹' Q v.1 v.2)
    (x := fun v => mid N M v.2 + (s v.1 + t)) (fun v => h.clopen.inter ((hQ v.1 v.2).preimage X.continuous_newC)) (fun v v' hv => ?_) ?_
    ((hH.comp_continuous X.continuous_newC).comp (· + t)) fun v y hy => ?_).trans ?_
  · refine (Disjoint.preimage _ ?_).mono inter_subset_right inter_subset_right
    by_cases h1 : v.1 = v'.1
    · obtain ⟨w, i⟩ := v
      obtain ⟨w', i'⟩ := v'
      obtain rfl : w = w' := h1
      exact hQd w fun h2 => hv (Prod.ext rfl h2)
    · exact (cyl_disjoint h1).mono (hQs _ _) (hQs _ _)
  · rw [← inter_iUnion]
    refine inter_eq_left.2 fun v _ => ?_
    have h1 : X.newC v ∈ ⋃ i, Q (pre m (X.newC v)) i := by rw [hQu]; rfl
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨(_, i), hi⟩
  · change H (X.newC y) + t = _
    rw [hx v.1 v.2 _ hy.2]; ring
  · refine congrArg (fun w : Word m × Fin M → ℝ => law w fun v => mid N M v.2 + (s v.1 + t)) (funext fun v => ?_)
    rw [h.mass v.1 _ (hQs _ _) (hQ _ _), hQv]
    push_cast; ring

variable {X} in
/-- **The mean of the shifts** (Section 11.3, step 2). -/
theorem Even.mean {m : ℕ} {U : Set X.V} {a : Word m → X.K} (h : X.Even U a) (hU : U.Nonempty) (R : Set X.V) (t : ℝ) :
    ∑ w, ((a w * X.N.ρ (cyl w) / (X.val 0 U).1 : X.K) : ℝ) * (X.lam R (X.N.θ (cyl w)) / (X.N.ρ (cyl w) : ℝ) + t) = X.lam R (X.val 0 U).2.2 / ((X.val 0 U).1 : ℝ) + t := by
  have h0 : 0 < (X.val 0 U).1 := (X.fillsOn_val 0).pos U (subset_univ _) h.clopen hU
  have h0' : ((X.val 0 U).1 : ℝ) ≠ 0 := by have h1 : (0 : ℝ) < ((X.val 0 U).1 : ℝ) := h0; exact h1.ne'
  have hρ : ∀ w : Word m, (X.N.ρ (cyl w) : ℝ) ≠ 0 := fun w => by
    have h1 : 0 < X.N.ρ (cyl w) := X.N.fills.pos _ (subset_univ _) (isClopen_cyl w) (cyl_nonempty w)
    have h2 : (0 : ℝ) < (X.N.ρ (cyl w) : ℝ) := h1
    exact h2.ne'
  have h2 : ∑ w, ((a w * X.N.ρ (cyl w) / (X.val 0 U).1 : X.K) : ℝ) = 1 := by
    have h3 := congrArg (fun r : X.K => (r : ℝ)) h.total
    change ((X.val 0 U).1 : ℝ) = ((∑ w, a w * X.N.ρ (cyl w) : X.K) : ℝ) at h3
    rw [← AddSubmonoidClass.coe_finsetSum, ← Finset.sum_div, Subfield.coe_div, ← h3, div_self h0']
  rw [Finset.sum_congr rfl fun w _ => mul_add _ _ t, Finset.sum_add_distrib, ← Finset.sum_mul, h2, one_mul, h.theta, X.lam_sum, Finset.sum_div]
  refine congrArg (· + t) (Finset.sum_congr rfl fun w _ => ?_)
  have h3 := hρ w
  push_cast
  field_simp

end Star

end Paper11
