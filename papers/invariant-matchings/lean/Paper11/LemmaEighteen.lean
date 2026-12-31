import Paper11.Layouts
import Paper11.Swap

/-!
# Paper 11: a coupling realized by a homeomorphism (Section 11.2, Lemma 18)

Two clopen sets with equal pairs carry locally constant heights. The entries of a coupling of the two height laws, multiplied by the common mass, are the masses of the
pieces of a common subdivision. The charges of the pieces are assigned along a spanning tree of the complete bipartite graph of the heights.
-/

namespace Paper11

open Set MeasureTheory Filter Topology ENNReal Function

/-- **Charges on a rectangle with given row and column sums.** All entries outside the first row and the first column are zero. -/
theorem exists_matrix {Γ : Type*} [AddCommGroup Γ] {m n : ℕ} (r : Fin (m + 1) → Γ) (c : Fin (n + 1) → Γ) (h : ∑ i, r i = ∑ j, c j) :
    ∃ γ : Fin (m + 1) → Fin (n + 1) → Γ, (∀ i, ∑ j, γ i j = r i) ∧ ∀ j, ∑ i, γ i j = c j := by
  let γ : Fin (m + 1) → Fin (n + 1) → Γ := Fin.cons (Fin.cons (r 0 - ∑ j : Fin n, c j.succ) fun j => c j.succ) fun i => Fin.cons (r i.succ) fun _ => 0
  refine ⟨γ, fun i => ?_, fun j => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.sum_univ_succ]
      change (r 0 - ∑ j : Fin n, c j.succ) + ∑ j : Fin n, c j.succ = r 0
      exact sub_add_cancel _ _
    · rw [Fin.sum_univ_succ]
      change r i.succ + ∑ _j : Fin n, (0 : Γ) = r i.succ
      rw [Finset.sum_const_zero, add_zero]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.sum_univ_succ]
      change (r 0 - ∑ j : Fin n, c j.succ) + ∑ i : Fin m, r i.succ = c 0
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := c)] at h
      rw [sub_add_eq_add_sub, h, add_sub_cancel_right]
    · rw [Fin.sum_univ_succ]
      change c j.succ + ∑ _i : Fin m, (0 : Γ) = c j.succ
      rw [Finset.sum_const_zero, add_zero]

/-- The finitely many heights of a locally constant function on a nonempty clopen set, in increasing order, and the pieces of the set. -/
theorem exists_heights {X : Type*} [TopologicalSpace X] [CompactSpace X] {U : Set X} (hU : IsClopen U) (hne : U.Nonempty) {h : X → ℝ} (hh : IsLocallyConstant h) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ) (A : Fin (m + 1) → Set X), StrictMono x ∧ (∀ i, IsClopen (A i)) ∧ (∀ i, (A i).Nonempty) ∧ Pairwise (Disjoint on A) ∧
      ⋃ i, A i = U ∧ ∀ i, ∀ y ∈ A i, h y = x i := by
  classical
  have hfin : (h '' U).Finite := (IsLocallyConstant.range_finite hh).subset (image_subset_range _ _)
  let s : Finset ℝ := hfin.toFinset
  have hs : s.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨h y, hfin.mem_toFinset.2 ⟨y, hy, rfl⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hs.choose_spec)
  let x := s.orderEmbOfFin hm
  have hx : ∀ v, v ∈ s ↔ ∃ i, x i = v := fun v => by
    have h1 := Finset.range_orderEmbOfFin s hm
    exact ⟨fun hv => by have h2 : v ∈ (s : Set ℝ) := hv; rw [← h1] at h2; exact h2, fun ⟨i, hi⟩ => by rw [← hi]; exact Finset.orderEmbOfFin_mem s hm i⟩
  refine ⟨m, x, fun i => U ∩ h ⁻¹' {x i}, x.strictMono, fun i => hU.inter (hh.isClopen_fiber _), fun i => ?_, fun i j hij => ?_, ?_, fun i y hy => hy.2⟩
  · obtain ⟨y, hy, hyx⟩ := hfin.mem_toFinset.1 ((hx _).2 ⟨i, rfl⟩)
    exact ⟨y, hy, hyx⟩
  · exact disjoint_left.2 fun y hy hy' => hij (x.injective ((Eq.symm hy.2).trans hy'.2))
  · ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro hy
      obtain ⟨i, hi⟩ := (hx (h y)).1 (hfin.mem_toFinset.2 ⟨y, hy, rfl⟩)
      exact ⟨i, hy, hi.symm⟩

section Pairs

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
  {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ κ' : Charge X (F × Γ)} {U V : Set X}

/-- Two subdivisions into clopen pieces with equal pairs are matched by one swap. -/
theorem exists_swap_pieces (hd : Disjoint U V) (hf : FillsOn κ U) (hf' : FillsOn κ' V) {ι : Type*} [Finite ι] {A B : ι → Set X} (hA : ∀ i, IsClopen (A i))
    (hB : ∀ i, IsClopen (B i)) (hAd : Pairwise (Disjoint on A)) (hBd : Pairwise (Disjoint on B)) (hAU : ⋃ i, A i = U) (hBV : ⋃ i, B i = V)
    (e : ∀ i, κ (A i) = κ' (B i)) : ∃ σ, IsSwap U V σ ∧ Carries κ κ' U σ ∧ ∀ i, ∀ x ∈ A i, σ x ∈ B i := by
  have h1 : ∀ i, A i ⊆ U := fun i => hAU ▸ subset_iUnion A i
  have h2 : ∀ i, B i ⊆ V := fun i => hBV ▸ subset_iUnion B i
  have h3 : ∀ i, ∃ τ, IsSwap (A i) (B i) τ ∧ Carries κ κ' (A i) τ := fun i =>
    exists_swap (hA i) (hB i) (hd.mono (h1 i) (h2 i)) (hf.mono (h1 i)) (hf'.mono (h2 i)) (e i)
  choose τ hτ hc using h3
  have h4 : Pairwise (Disjoint on fun i => A i ∪ B i) := fun i j hij => by
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hAd hij, hd.mono (h1 i) (h2 j)⟩, disjoint_union_right.2 ⟨(hd.mono (h1 j) (h2 i)).symm, hBd hij⟩⟩
  obtain ⟨σ, hσ, h5⟩ := IsSwap.glue hA hB h4 hτ
  have h6 := Carries.glue hA h4 hσ hτ h5 hc
  rw [hAU, hBV] at hσ
  rw [hAU] at h6
  exact ⟨σ, hσ, h6, fun i x hx => by rw [h5 i x (Or.inl hx)]; exact (hτ i).left x hx⟩

end Pairs

/-! ### Lemma 18 -/

section Realize

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {K : Subfield ℝ} {Γ : Type*} [AddCommGroup Γ] {κ κ' : Charge X (K × Γ)} {U V : Set X} {vol : Measure X}

/-- The normalized law of the heights on a set. -/
noncomputable def heightLaw (vol : Measure X) (U : Set X) (h : X → ℝ) : Measure ℝ := (vol U)⁻¹ • (vol.restrict U).map h

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] in
/-- The height law from the pieces on which the height is constant. -/
theorem heightLaw_eq (hvol : ∀ W, IsClopen W → vol W = ENNReal.ofReal ((κ W).1 : ℝ)) (hU : IsClopen U) (h0 : 0 < (κ U).1) {ι : Type*} [Fintype ι] {A : ι → Set X}
    {x : ι → ℝ} (hA : ∀ i, IsClopen (A i)) (hd : Pairwise (Disjoint on A)) (hAU : ⋃ i, A i = U) {h : X → ℝ} (hh : IsLocallyConstant h) (hx : ∀ i, ∀ y ∈ A i, h y = x i) :
    heightLaw vol U h = law (fun i => ((κ (A i)).1 / (κ U).1 : ℝ)) x := by
  have hm : Measurable h := hh.continuous.measurable
  have h0' : (0 : ℝ) < (κ U).1 := h0
  ext s hs
  rw [heightLaw, law, smul_apply, sum_apply, Measure.map_apply hm hs, ← hAU, Measure.restrict_apply (hm hs), inter_iUnion,
    measure_iUnion (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right) fun i => (hm hs).inter (hA i).2.measurableSet, tsum_fintype, hAU, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases h1 : x i ∈ s
  · have h2 : h ⁻¹' s ∩ A i = A i := inter_eq_right.2 fun y hy => by rw [mem_preimage, hx i y hy]; exact h1
    rw [h2, indicator_of_mem h1, Pi.one_apply, mul_one, hvol U hU, hvol _ (hA i), ← ENNReal.ofReal_inv_of_pos h0', ← ENNReal.ofReal_mul (inv_nonneg.2 h0'.le), div_eq_inv_mul]
  · have h2 : h ⁻¹' s ∩ A i = ∅ := eq_empty_of_forall_notMem fun y hy => h1 (by have h3 := hy.1; rw [mem_preimage, hx i y hy.2] at h3; exact h3)
    rw [h2, indicator_of_notMem h1, measure_empty, mul_zero, mul_zero]

/-- **Lemma 18.** Let `U` and `V` have equal pairs, and let both sets carry locally constant heights. For every `η > 0` there is a swap that carries the pair and whose mean absolute
height difference is below the quantile distance of the two height laws plus `η`. -/
theorem lemma18 (hvol : ∀ W, IsClopen W → vol W = ENNReal.ofReal ((κ W).1 : ℝ)) (hvol' : ∀ W, IsClopen W → vol W = ENNReal.ofReal ((κ' W).1 : ℝ)) (hU : IsClopen U)
    (hV : IsClopen V) (hd : Disjoint U V) (hf : FillsOn κ U) (hf' : FillsOn κ' V) (e : κ U = κ' V) (hne : U.Nonempty) {h h' : X → ℝ} (hh : IsLocallyConstant h)
    (hh' : IsLocallyConstant h') {η : ℝ} (hη : 0 < η) : ∃ σ, IsSwap U V σ ∧ Carries κ κ' U σ ∧
      ∫⁻ y in U, ENNReal.ofReal |h' (σ y) - h y| ∂vol < vol U * (qdist (heightLaw vol U h) (heightLaw vol V h') + ENNReal.ofReal η) := by
  have h0 : 0 < (κ U).1 := hf.pos U Subset.rfl hU hne
  have hneV : V.Nonempty := Charge.nonempty_of_pos (κ := κ') (by rw [← e]; exact h0)
  obtain ⟨m, x, A, hx, hA, hAne, hAd, hAU, hAx⟩ := exists_heights hU hne hh
  obtain ⟨n, y, B, hy, hB, hBne, hBd, hBV, hBy⟩ := exists_heights hV hneV hh'
  have hAs : ∀ i, A i ⊆ U := fun i => hAU ▸ subset_iUnion A i
  have hBs : ∀ i, B i ⊆ V := fun i => hBV ▸ subset_iUnion B i
  let M : K := (κ U).1
  have hM : M ≠ 0 := h0.ne'
  let p : Fin (m + 1) → K := fun i => (κ (A i)).1 / M
  let q : Fin (n + 1) → K := fun j => (κ' (B j)).1 / M
  have hsA : ∑ i, κ (A i) = κ U := by rw [← hAU, κ.iUnion A hA hAd]
  have hsB : ∑ j, κ' (B j) = κ' V := by rw [← hBV, κ'.iUnion B hB hBd]
  have hp : ∀ i, 0 < p i := fun i => div_pos (hf.pos _ (hAs i) (hA i) (hAne i)) h0
  have hq : ∀ j, 0 < q j := fun j => div_pos (hf'.pos _ (hBs j) (hB j) (hBne j)) h0
  have h1 : ∑ i, p i = 1 := by
    rw [← Finset.sum_div, ← Prod.fst_sum, hsA, div_self hM]
  have h2 : ∑ j, q j = 1 := by
    rw [← Finset.sum_div, ← Prod.fst_sum, hsB, ← e, div_self hM]
  obtain ⟨c, hc, hcr, hcc, hcost⟩ := exists_coupling hp hq h1 h2 hx.monotone hy.monotone hη
  obtain ⟨γ, hγr, hγc⟩ := exists_matrix (fun i => (κ (A i)).2) (fun j => (κ' (B j)).2) (by rw [← Prod.snd_sum, ← Prod.snd_sum, hsA, hsB, e])
  let w : Fin (m + 1) → Fin (n + 1) → K × Γ := fun i j => (M * c i j, γ i j)
  have hw : ∀ i j, 0 < (w i j).1 := fun i j => mul_pos h0 (hc i j)
  have hwr : ∀ i, ∑ j, w i j = κ (A i) := fun i => Prod.ext (by
    rw [Prod.fst_sum]
    change ∑ j, M * c i j = _
    rw [← Finset.mul_sum, hcr i, mul_div_cancel₀ _ hM]) (by rw [Prod.snd_sum]; exact hγr i)
  have hwc : ∀ j, ∑ i, w i j = κ' (B j) := fun j => Prod.ext (by
    rw [Prod.fst_sum]
    change ∑ i, M * c i j = _
    rw [← Finset.mul_sum, hcc j, mul_div_cancel₀ _ hM]) (by rw [Prod.snd_sum]; exact hγc j)
  -- the pieces of the rows and of the columns
  have h3 := fun i => hf.split (w i) (hw i) (hAs i) (hA i) (hwr i)
  choose P hPc hPne hPd hPU hPw using h3
  have h4 := fun j => hf'.split (fun i => w i j) (fun i => hw i j) (hBs j) (hB j) (hwc j)
  choose Q hQc hQne hQd hQU hQw using h4
  have hPs : ∀ i j, P i j ⊆ A i := fun i j => hPU i ▸ subset_iUnion (P i) j
  have hQs : ∀ i j, Q j i ⊆ B j := fun i j => hQU j ▸ subset_iUnion (Q j) i
  let ι := Fin (m + 1) × Fin (n + 1)
  have hPd' : Pairwise (Disjoint on fun v : ι => P v.1 v.2) := fun v v' hv => by
    by_cases h : v.1 = v'.1
    · obtain ⟨i, j⟩ := v
      obtain ⟨i', j'⟩ := v'
      obtain rfl : i = i' := h
      exact hPd i fun h' => hv (Prod.ext rfl h')
    · exact (hAd h).mono (hPs _ _) (hPs _ _)
  have hQd' : Pairwise (Disjoint on fun v : ι => Q v.2 v.1) := fun v v' hv => by
    by_cases h : v.2 = v'.2
    · obtain ⟨i, j⟩ := v
      obtain ⟨i', j'⟩ := v'
      obtain rfl : j = j' := h
      exact hQd j fun h' => hv (Prod.ext h' rfl)
    · exact (hBd h).mono (hQs _ _) (hQs _ _)
  have hPU' : ⋃ v : ι, P v.1 v.2 = U := by rw [← hAU, iUnion_prod']; exact iUnion_congr hPU
  have hQV' : ⋃ v : ι, Q v.2 v.1 = V := by rw [← hBV, iUnion_prod', iUnion_comm]; exact iUnion_congr hQU
  obtain ⟨σ, hσ, hcar, hσm⟩ := exists_swap_pieces hd hf hf' (fun v : ι => hPc v.1 v.2) (fun v : ι => hQc v.2 v.1) hPd' hQd' hPU' hQV' fun v => (hPw _ _).trans (hQw _ _).symm
  refine ⟨σ, hσ, hcar, ?_⟩
  -- the cost
  have h5 : ∀ v : ι, ∫⁻ z in P v.1 v.2, ENNReal.ofReal |h' (σ z) - h z| ∂vol = ENNReal.ofReal (M * ((c v.1 v.2 : ℝ) * |x v.1 - y v.2|)) := fun v => by
    have h6 : ∫⁻ z in P v.1 v.2, ENNReal.ofReal |h' (σ z) - h z| ∂vol = ∫⁻ _ in P v.1 v.2, ENNReal.ofReal |x v.1 - y v.2| ∂vol :=
      setLIntegral_congr_fun (hPc _ _).2.measurableSet fun z hz => by
        rw [hAx v.1 z (hPs _ _ hz), hBy v.2 (σ z) (hQs _ _ (hσm v z hz)), abs_sub_comm]
    have h7 : (0 : ℝ) ≤ (M : ℝ) * (c v.1 v.2 : ℝ) := (hw v.1 v.2).le
    rw [h6, setLIntegral_const, hvol _ (hPc _ _), hPw, mul_comm]
    change ENNReal.ofReal ((M : ℝ) * (c v.1 v.2 : ℝ)) * _ = _
    rw [← ENNReal.ofReal_mul h7, mul_assoc]
  have h8 : ∫⁻ z in U, ENNReal.ofReal |h' (σ z) - h z| ∂vol = vol U * ENNReal.ofReal (∑ i, ∑ j, (c i j : ℝ) * |x i - y j|) := by
    have h9 := lintegral_iUnion (μ := vol) (fun v : ι => (hPc v.1 v.2).2.measurableSet) hPd' fun z => ENNReal.ofReal |h' (σ z) - h z|
    rw [hPU'] at h9
    have h10 : ∀ i j, (0 : ℝ) ≤ (c i j : ℝ) * |x i - y j| := fun i j => mul_nonneg (hc i j).le (abs_nonneg _)
    rw [h9, tsum_fintype, Finset.sum_congr rfl fun v _ => h5 v, hvol U hU, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (κ U).1 from h0.le),
      ← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (show (0 : ℝ) ≤ (κ U).1 from h0.le) (h10 _ _), Fintype.sum_prod_type, Finset.mul_sum]
    simp only [Finset.mul_sum]
  have h11 : heightLaw vol U h = law (re p) x := heightLaw_eq hvol hU h0 hA hAd hAU hh hAx
  have h12 : heightLaw vol V h' = law (re q) y := by
    rw [heightLaw_eq hvol' hV (by rw [← e]; exact h0) hB hBd hBV hh' hBy, ← e]; rfl
  rw [h8, h11, h12]
  have h13 : vol U ≠ 0 := by rw [hvol U hU]; exact (ENNReal.ofReal_pos.2 (show (0 : ℝ) < (κ U).1 from h0)).ne'
  have h14 : vol U ≠ ⊤ := by rw [hvol U hU]; exact ENNReal.ofReal_ne_top
  exact ENNReal.mul_lt_mul_right h13 h14 hcost

end Realize

end Paper11
