import Paper11.ArmErrors

/-!
# Paper 11: Lemma 19 (Section 11.3)

For most choices of the arms there is, for every clopen set and every tolerance, a locally constant potential which is constant on every slice, whose differences are close to `c_j` on a
clopen part of `L` and to `0` elsewhere on the centers.
-/

namespace Paper11

open Set Function Topology MeasureTheory Paper3 PartialForests BlockTreeSpec Charges Word
open scoped ENNReal

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-- **Prescribed pairs near a choice of an arm.** The sources are small clopen sets on which the indicator function of `W` is constant, and every map that matches them with the same sets
lies in the given neighborhood. -/
theorem exists_pairs (v : Later p) (τ : X.ArmSpace v) {N : Set (X.ArmSpace v)} (hN : N ∈ nhds τ) {W : Set X.V} (hW : IsClopen W) :
    ∃ (k : ℕ) (P : Fin k → Set X.V), (∀ i, IsClopen (P i)) ∧ (∀ i, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧ ⋃ i, P i = X.src v ∧ (∀ i, P i ⊆ W ∨ Disjoint (P i) W) ∧
      ∀ σ : X.ArmSpace v, (∀ i, σ.1 ⁻¹' P i = τ.1 ⁻¹' P i) → σ ∈ N := by
  obtain ⟨sm, hmono, hloc, hsm⟩ := exists_small_cells τ hN
  obtain ⟨k, P, hP, hPne, hPd, hPU, hPs⟩ := exists_clopen_partition (X.isClopen_src v) (p := fun U => sm U ∧ (U ⊆ W ∨ Disjoint U W))
    (fun U V hUV hV => ⟨hmono U V hUV hV.1, hV.2.imp hUV.trans fun h => h.mono_left hUV⟩) fun x _ => by
      obtain ⟨O, hO, hxO, h1⟩ := hloc x
      by_cases hx : x ∈ W
      · exact ⟨O ∩ W, hO.inter hW.2, ⟨hxO, hx⟩, hmono _ _ inter_subset_left h1, Or.inl inter_subset_right⟩
      · exact ⟨O \ W, hO.sdiff hW.1, ⟨hxO, hx⟩, hmono _ _ sdiff_subset h1, Or.inr disjoint_sdiff_left⟩
  exact ⟨k, P, hP, hPne, hPd, hPU, fun i => (hPs i).2, hsm P hPU fun i => (hPs i).1⟩

omit X in
/-- The sum of the bounds of all arms. -/
theorem sum_bound (d : ℕ) {a A b : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : 0 ≤ b) :
    ∑ _ : Bool, ∑ _ : Fin d, (2 * ENNReal.ofReal d * ENNReal.ofReal a + ENNReal.ofReal A * ENNReal.ofReal (2 * b)) = ENNReal.ofReal (2 * (d * (2 * d * a + A * (2 * b)))) := by
  have h1 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, h1,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- **The approximation near a given choice** (Section 11.3). -/
theorem exists_close {R : Set X.V} (hR : IsClopen R) {ε : ℝ} (hε : 0 < ε) (θ₀ : X.Choices) {O : Set X.Choices} (hO : IsOpen O) (hθ : θ₀ ∈ O) :
    ∃ θ ∈ O, ∃ P, IsLocallyConstant P ∧ X.SliceConst P ∧ X.err θ R P < ENNReal.ofReal ε := by
  classical
  have hd0 : (0 : ℝ) < p.d := by have h := p.three_le; exact_mod_cast (by omega : 0 < p.d)
  let A : ℝ := (X.vol univ).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  -- the two tolerances
  let e₀ : ℝ := ε / (16 * p.d ^ 2)
  let ε₀ : ℝ := ε / (16 * p.d * (A + 1))
  have he₀ : 0 < e₀ := by positivity
  have hε₀ : 0 < ε₀ := by positivity
  -- the clopen neighborhood of `L ∩ R`
  have hLR : IsClosed (X.LV ∩ R) := X.isClosed_LV.inter hR.1
  obtain ⟨W₀, hW₀, hLW₀, hW₀e⟩ := exists_clopen_near X.vol hLR (ε := ENNReal.ofReal e₀) (ENNReal.ofReal_pos.2 he₀).ne'
  let W : Set X.V := W₀ ∩ range (X.ce false)
  have hW : IsClopen W := hW₀.inter (X.emb_ce false).isClopen_range
  have hLW : X.LV ∩ R ⊆ W := fun v hv => ⟨hLW₀ hv, X.LV_subset hv.1⟩
  have hWs : W ⊆ range (X.ce false) := inter_subset_right
  have hWe : X.vol (W \ (X.LV ∩ R)) ≤ ENNReal.ofReal e₀ := (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans hW₀e.le
  -- the prescribed pairs
  obtain ⟨N, hN, hNO⟩ := (isOpen_pi_iff'.1 hO) θ₀ hθ
  choose k P hP hPne hPd hPU hPW hPN using fun v => X.exists_pairs v (θ₀ v) ((hN v).1.mem_nhds (hN v).2) hW
  let V : ∀ v, Fin (k v) → Set X.V := fun v i => (θ₀ v).1 ⁻¹' P v i
  have hV : ∀ v i, IsClopen (V v i) := fun v i => (hP v i).preimage (θ₀ v).1.continuous
  have hsw : ∀ v, IsSwap (X.src v) (X.tgt v) (θ₀ v).1 := fun v => (θ₀ v).2.1
  have hVU : ∀ v, ⋃ i, V v i = X.tgt v := fun v => by rw [← preimage_iUnion, hPU]; exact (hsw v).preimage_left
  have hVd : ∀ v, Pairwise (Disjoint on V v) := fun v i j hij => (hPd v hij).preimage _
  have hPs : ∀ v i, P v i ⊆ X.src v := fun v i => hPU v ▸ subset_iUnion (P v) i
  have hVs : ∀ v i, V v i ⊆ X.tgt v := fun v i => hVU v ▸ subset_iUnion (V v) i
  have hPV : ∀ v i, X.val (X.shift v.1 v.2) (P v i) = X.val 0 (V v i) := fun v i => ((θ₀ v).2.2 (P v i) (hPs v i) (hP v i)).symm
  -- the level
  let I := Σ v : Later p, Fin (k v)
  let U' : I → Set X.Cell := fun i => Subtype.val '' (X.ce i.1.1 ⁻¹' P i.1 i.2)
  let V' : I → Set X.Cell := fun i => X.la i.1.1 ⁻¹' V i.1 i.2
  have hU' : ∀ i, IsClopen (U' i) := fun i => X.isClopen_cell_preimage i.1.1 (hP i.1 i.2)
  have hV' : ∀ i, IsClopen (V' i) := fun i => (hV i.1 i.2).preimage (X.emb_la i.1.1).cont
  obtain ⟨m₁, hm₁⟩ := exists_level_prod hU'
  obtain ⟨m₂, hm₂⟩ := exists_level_prod hV'
  let m := max m₁ m₂
  have hUr : ∀ i x, Resolves m {ω | (x, ω) ∈ U' i} := fun i x => (hm₁ i x).mono (le_max_left _ _)
  have hVr : ∀ i x, Resolves m {ω | (x, ω) ∈ V' i} := fun i x => (hm₂ i x).mono (le_max_right _ _)
  have hUe : ∀ v i, X.Even (P v i) fun w : Word m => (X.S.kkPair (X.sec (U' ⟨v, i⟩) w)).1 := fun v i => by
    have h1 := X.even_cs v.1 (hU' ⟨v, i⟩) (by rintro _ ⟨c, -, rfl⟩; exact c.2) (hUr ⟨v, i⟩)
    rwa [show X.cs v.1 (U' ⟨v, i⟩) = P v i from X.cs_preimage v.1 (hPs v i)] at h1
  have hVe : ∀ v i, X.Even (V v i) fun w : Word m => (X.S.kkPair (X.sec (V' ⟨v, i⟩) w)).1 := fun v i => by
    have h1 := X.even_la v.1 (hV' ⟨v, i⟩) (hVr ⟨v, i⟩)
    rwa [show X.la v.1 '' V' ⟨v, i⟩ = V v i from image_preimage_eq_of_subset fun y hy => by obtain ⟨x, -, hx⟩ := hVs v i hy; exact ⟨x, hx⟩] at h1
  -- the heights
  obtain ⟨H, hH, hHd⟩ := X.exists_spread R m hε₀ (T := p.d) hd0.le
  let t : ∀ v : Later p, Fin (k v) → ℝ := fun v i => if P v i ⊆ W then gap n v.1 v.2.1 else 0
  have ht : ∀ v i, P v i ⊆ W → t v i = gap n v.1 v.2.1 := fun v i h => ite_eq_left h
  have ht' : ∀ v i, Disjoint (P v i) W → t v i = 0 := fun v i h => ite_eq_right fun h2 => by
    obtain ⟨x, hx⟩ := hPne v i
    exact disjoint_left.1 h hx (h2 hx)
  -- the matched pairs
  choose σ hσ hσc hσe using fun v i => X.exists_matched R hε₀ hH hHd v (hUe v i) (hVe v i) (hPs v i) (hVs v i) (hPne v i) (hPV v i) hR.1 hLW (hPW v i) (ht v i) (ht' v i)
  have hglue : ∀ v, ∃ τ : X.ArmSpace v, ∀ i, ∀ x ∈ P v i ∪ V v i, τ.1 x = σ v i x := fun v => by
    have hdis : Pairwise (Disjoint on fun i => P v i ∪ V v i) := fun i j hij => by
      have h1 : ∀ i j, Disjoint (P v i) (V v j) := fun i j => (X.disjoint_arm v).mono (hPs v i) (hVs v j)
      exact (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hPd v hij, h1 i j⟩, disjoint_union_right.2 ⟨(h1 j i).symm, hVd v hij⟩⟩)
    obtain ⟨τ, h1, h2⟩ := IsSwap.glue (hP v) (hV v) hdis (hσ v)
    have h3 := Carries.glue (hP v) hdis h1 (hσ v) h2 (hσc v)
    rw [hPU] at h1 h3
    rw [hVU] at h1
    exact ⟨⟨⟨τ, h1.cont⟩, h1, h3⟩, h2⟩
  choose θ hθσ using hglue
  have hmaps : ∀ v i, ∀ x ∈ P v i, (θ v).1 x ∈ V v i := fun v i x hx => by rw [hθσ v i x (Or.inl hx)]; exact (hσ v i).left x hx
  refine ⟨θ, hNO fun v _ => hPN v (θ v) fun i => (θ v).2.1.preimage_piece (hPU v) (hVU v) (hVd v) (hmaps v) i, X.pot H W, X.pot_lc hH hW, ⟨H, fun y => ?_⟩, ?_⟩
  · -- the potential is constant on the slices
    have h1 : X.up y ∉ W := fun h => by obtain ⟨c, hc⟩ := hWs h; exact X.ce_ne_up false c y hc
    rw [pot, indicator_of_notMem h1, mul_zero, sub_zero]; rfl
  -- the sum of the errors
  have h1 : ∀ e j, ∫⁻ v in range (X.ce e), ENNReal.ofReal |X.pot H W ((X.sys θ).t (armName e j) v) - X.pot H W v - X.wanted R e j v| ∂X.vol ≤
      2 * ENNReal.ofReal p.d * X.vol (W \ (X.LV ∩ R)) + X.vol univ * ENNReal.ofReal (2 * ε₀) := fun e j => by
    by_cases hj : j = 0
    · subst hj
      refine (X.err_first hLW hWs e θ hR.1 hW).trans (le_trans ?_ le_self_add)
      gcongr
      exact le_mul_of_one_le_left zero_le one_le_two
    · rw [show armName e j = .inr (e, ⟨j, hj⟩) from dite_eq_right hj]
      refine X.err_later hLW hWs hH (e, ⟨j, hj⟩) (θ (e, ⟨j, hj⟩)).1.continuous (hP _) (hPd _) (hPU _) (hPW _) (ht (e, ⟨j, hj⟩)) (ht' (e, ⟨j, hj⟩)) (θ (e, ⟨j, hj⟩)).2.1.left (fun i => ?_) hR.1 hW
      refine le_trans (le_of_eq ?_) (hσe (e, ⟨j, hj⟩) i)
      exact setLIntegral_congr_fun (hP _ i).1.measurableSet fun y hy => by rw [hθσ (e, ⟨j, hj⟩) i y (Or.inl hy)]
  have h2 : X.vol univ = ENNReal.ofReal A := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  calc X.err θ R (X.pot H W) ≤ ∑ _ : Bool, ∑ _ : Fin p.d, (2 * ENNReal.ofReal p.d * X.vol (W \ (X.LV ∩ R)) + X.vol univ * ENNReal.ofReal (2 * ε₀)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun j _ => h1 e j
    _ ≤ ∑ _ : Bool, ∑ _ : Fin p.d, (2 * ENNReal.ofReal p.d * ENNReal.ofReal e₀ + ENNReal.ofReal A * ENNReal.ofReal (2 * ε₀)) := by
        rw [← h2]; gcongr
    _ = ENNReal.ofReal (2 * (p.d * (2 * p.d * e₀ + A * (2 * ε₀)))) := sum_bound p.d he₀.le hA hε₀.le
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        have h3 : 2 * (p.d * (2 * p.d * e₀)) = ε / 4 := by change 2 * (p.d * (2 * p.d * (ε / (16 * p.d ^ 2)))) = ε / 4; field_simp; ring
        have h4 : 2 * (p.d * (A * (2 * ε₀))) ≤ ε / 4 := by
          have h5 : 2 * (p.d * (A * (2 * ε₀))) = ε / 4 * (A / (A + 1)) := by change 2 * (p.d * (A * (2 * (ε / (16 * p.d * (A + 1)))))) = _; field_simp; ring
          rw [h5]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
        linarith

/-- The clopen sets of the vertex space are countable in number. -/
theorem countable_clopens : Countable {R : Set X.V // IsClopen R} := by
  classical
  have h1 : Countable (LocallyConstant X.V Bool) := countable_locallyConstant (X := X.V) (K := Bool)
  let f : {R : Set X.V // IsClopen R} → LocallyConstant X.V Bool := fun R => ⟨fun v => decide (v ∈ R.1), by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    by_cases h : v ∈ R.1
    · filter_upwards [R.2.2.mem_nhds h] with v' h'; rw [decide_eq_true h, decide_eq_true h']
    · filter_upwards [R.2.1.isOpen_compl.mem_nhds h] with v' h'; rw [decide_eq_false h, decide_eq_false h']⟩
  refine Function.Injective.countable (f := f) fun R R' h => Subtype.ext (Set.ext fun v => ?_)
  have h2 : decide (v ∈ R.1) = decide (v ∈ R'.1) := LocallyConstant.congr_fun h v
  exact decide_eq_decide.1 h2

/-- The choices of the arms with an approximation of a given quality. -/
def Approx (R : Set X.V) (ε : ℝ) : Set X.Choices := {θ | ∃ P, IsLocallyConstant P ∧ X.SliceConst P ∧ X.err θ R P < ENNReal.ofReal ε}

/-- **Lemma 19.** For every clopen set and every tolerance the choices of the arms with an approximation form a dense open set. So a dense countable intersection of open sets consists of
choices with approximations for every clopen set and every tolerance. -/
theorem lemma19 : (∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → IsOpen (X.Approx R ε) ∧ Dense (X.Approx R ε)) ∧
    ∃ G : Set X.Choices, IsGδ G ∧ Dense G ∧ ∀ θ ∈ G, ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → θ ∈ X.Approx R ε := by
  have h1 : ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → IsOpen (X.Approx R ε) ∧ Dense (X.Approx R ε) := fun R hR ε hε => by
    refine ⟨?_, fun θ₀ => mem_closure_iff.2 fun O hO hθ => X.exists_close hR hε θ₀ hO hθ⟩
    have h2 : X.Approx R ε = ⋃ P : {P : X.V → ℝ // IsLocallyConstant P ∧ X.SliceConst P}, {θ | X.err θ R P.1 < ENNReal.ofReal ε} := by
      ext θ
      rw [mem_iUnion]
      exact ⟨fun ⟨P, h3, h4, h5⟩ => ⟨⟨P, h3, h4⟩, h5⟩, fun ⟨P, h⟩ => ⟨P.1, P.2.1, P.2.2, h⟩⟩
    rw [h2]
    exact isOpen_iUnion fun P => X.isOpen_err R P.2.1 _
  refine ⟨h1, ?_⟩
  have := X.countable_clopens
  have := (X.choices_space).2
  have := (X.choices_space).1
  let ι := {R : Set X.V // IsClopen R} × ℕ
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => Nat.one_div_pos_of_nat
  refine ⟨⋂ i : ι, X.Approx i.1.1 (1 / (i.2 + 1)), IsGδ.iInter_of_isOpen fun i => (h1 _ i.1.2 _ (hpos _)).1, dense_iInter_of_isOpen (fun i => (h1 _ i.1.2 _ (hpos _)).1) fun i => (h1 _ i.1.2 _ (hpos _)).2,
    fun θ hθ R hR ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨P, h2, h3, h4⟩ := mem_iInter.1 hθ (⟨R, hR⟩, k)
  exact ⟨P, h2, h3, h4.trans_le (ENNReal.ofReal_le_ofReal hk.le)⟩

end Star

end Paper11
