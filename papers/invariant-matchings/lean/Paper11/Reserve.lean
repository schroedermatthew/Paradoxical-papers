import Paper11.StarNumbers
import Paper11.Totals

/-!
# Paper 11: places for the arms (Section 9.2)

Each extra layer has the pair `(a, b)`. For each arm we reserve a small clopen piece of mass `n ε` and charge zero. For `t = + ε` the reserved piece of a later layer passes to
the first arm of its group. For `t = - ε` the corresponding piece in the layer of the first arm passes to the later arm. This gives two partitions with the masses `a + c_j t`.
-/

namespace Paper11

open Set Function

variable {p : Par}

/-- The pair of one layer. -/
noncomputable def layerVal (B : Base p.Fam) : Charge B.P (B.K × (p.Fam → ℚ)) := (B.ν.map (AddMonoidHom.mulLeft (bracket p.d : B.K))).pair (B.μ (-(p.d : ℚ) • p.one))

theorem layerPair_eq (S : Frame p) : S.layerPair = layerVal S.B := rfl

theorem layerVal_univ (B : Base p.Fam) : layerVal B univ = ((bracket p.d : B.K), -(p.d : ℚ) • p.one) := by
  refine Prod.ext ?_ (B.μ_univ _)
  change (bracket p.d : B.K) * B.ν univ = _
  rw [B.ν_univ, mul_one]

theorem fillsOn_layerVal (B : Base p.Fam) : FillsOn (layerVal B) univ := FillsOn.scale (B.fills _) (by exact_mod_cast bracket_pos p.one_le_d)

/-- The reserved pieces, one for each arm, with the number `ε`. -/
structure Reserve (p : Par) (B : Base p.Fam) (n : ℕ) where
  ε : ℚ
  pos : 0 < ε
  small : 4 * (p.d * n * ε) < bracket p.d
  Q : Fin p.d → Set B.P
  clopen : ∀ j, IsClopen (Q j)
  disj : Pairwise (Disjoint on Q)
  value : ∀ j, layerVal B (Q j) = (((n * ε : ℚ) : B.K), 0)

theorem exists_reserve (B : Base p.Fam) {n : ℕ} (hn : 0 < n) : Nonempty (Reserve p B n) := by
  have hd : (0 : ℚ) < p.d := by exact_mod_cast p.one_le_d
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hb := bracket_pos p.one_le_d
  let ε : ℚ := bracket p.d / (8 * (p.d * n))
  have hε : 0 < ε := div_pos hb (by positivity)
  have h1 : (p.d : ℚ) * n * ε = bracket p.d / 8 := by simp only [ε]; field_simp
  let v : Option (Fin p.d) → B.K × (p.Fam → ℚ) := fun o => o.elim (((bracket p.d - p.d * n * ε : ℚ) : B.K), -(p.d : ℚ) • p.one) fun _ => (((n * ε : ℚ) : B.K), 0)
  have hv : ∀ o, 0 < (v o).1 := fun o => by
    cases o with
    | none => change (0 : B.K) < ((bracket p.d - p.d * n * ε : ℚ) : B.K); rw [h1]; exact_mod_cast (by linarith : (0 : ℚ) < bracket p.d - bracket p.d / 8)
    | some j => change (0 : B.K) < ((n * ε : ℚ) : B.K); exact_mod_cast mul_pos hn' hε
  have hs : ∑ o, v o = layerVal B univ := by
    have h2 : ∑ j : Fin p.d, v (some j) = p.d • ((((n * ε : ℚ) : B.K), 0) : B.K × (p.Fam → ℚ)) := by
      refine (Finset.sum_const _).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
    rw [Fintype.sum_option, h2, layerVal_univ]
    refine Prod.ext ?_ ?_
    · change ((bracket p.d - p.d * n * ε : ℚ) : B.K) + p.d • ((n * ε : ℚ) : B.K) = _
      rw [nsmul_eq_mul]; push_cast; ring
    · change -(p.d : ℚ) • p.one + p.d • (0 : p.Fam → ℚ) = _
      rw [smul_zero, add_zero]
  obtain ⟨P, hP, -, hd', -, hval⟩ := (fillsOn_layerVal B).split v hv Subset.rfl isClopen_univ hs
  exact ⟨⟨ε, hε, by rw [h1]; linarith, fun j => P (some j), fun j => hP _, fun i j hij => hd' fun h => hij (Option.some.inj h), fun j => hval (some j)⟩⟩

namespace Reserve

variable {B : Base p.Fam} {n q : ℕ} (R : Reserve p B n) (hd : p.d = q * n) (hq : 0 < q) (hn : 0 < n)

open Classical in
/-- The index of a point of the layer number `i` in the partition for the sign `b`. -/
noncomputable def idx (b : Bool) (i : Fin p.d) (x : B.P) : Fin p.d :=
  if b then (if n ≤ i.1 ∧ x ∈ R.Q i then lead hd hq hn i else i)
  else if h : ∃ j : Fin p.d, n ≤ j.1 ∧ lead hd hq hn j = i ∧ x ∈ R.Q j then h.choose else i

theorem idx_true (i j : Fin p.d) (x : B.P) :
    R.idx hd hq hn true i x = j ↔ ((n ≤ i.1 ∧ x ∈ R.Q i) ∧ lead hd hq hn i = j) ∨ (¬ (n ≤ i.1 ∧ x ∈ R.Q i) ∧ i = j) := by
  rw [idx, ite_eq_left rfl]
  by_cases h : n ≤ i.1 ∧ x ∈ R.Q i
  · rw [ite_eq_left h]; exact ⟨fun h' => Or.inl ⟨h, h'⟩, fun h' => h'.elim (fun h'' => h''.2) fun h'' => absurd h h''.1⟩
  · rw [ite_eq_right h]; exact ⟨fun h' => Or.inr ⟨h, h'⟩, fun h' => h'.elim (fun h'' => absurd h''.1 h) fun h'' => h''.2⟩

theorem idx_false (i j : Fin p.d) (x : B.P) : R.idx hd hq hn false i x = j ↔
    (n ≤ j.1 ∧ lead hd hq hn j = i ∧ x ∈ R.Q j) ∨ ((¬ ∃ j : Fin p.d, n ≤ j.1 ∧ lead hd hq hn j = i ∧ x ∈ R.Q j) ∧ i = j) := by
  rw [idx, ite_eq_right Bool.false_ne_true]
  by_cases h : ∃ j : Fin p.d, n ≤ j.1 ∧ lead hd hq hn j = i ∧ x ∈ R.Q j
  · rw [dite_eq_left h]
    have h1 := h.choose_spec
    constructor
    · intro h'; rw [← h']; exact Or.inl h1
    · rintro (h' | h')
      · by_contra hne
        exact disjoint_left.1 (R.disj hne) h1.2.2 h'.2.2
      · exact absurd h h'.1
  · rw [dite_eq_right h]
    constructor
    · intro h'; exact Or.inr ⟨h, h'⟩
    · rintro (h' | h')
      · exact absurd ⟨j, h'⟩ h
      · exact h'.2

theorem lead_ne {i : Fin p.d} (hi : n ≤ i.1) : lead hd hq hn i ≠ i := fun h => by
  have h1 := lead_lt hd hq hn i
  rw [h] at h1; omega

/-- The index stays in the group. -/
theorem grp_idx (b : Bool) (i : Fin p.d) (x : B.P) : grp n (R.idx hd hq hn b i x) = grp n i := by
  cases b
  · rcases (R.idx_false hd hq hn i _ x).1 rfl with h | h
    · rw [← h.2.1, grp_lead]
      congr 1; rw [h.2.1]
    · exact congrArg (grp n) h.2.symm
  · rcases (R.idx_true hd hq hn i _ x).1 rfl with h | h
    · rw [← h.2, grp_lead]
    · exact congrArg (grp n) h.2.symm

/-- One of the two indices is the number of the layer. -/
theorem idx_two (i : Fin p.d) (x : B.P) : R.idx hd hq hn true i x = i ∨ R.idx hd hq hn false i x = i := by
  by_cases hi : n ≤ i.1
  · refine Or.inr ((R.idx_false hd hq hn i i x).2 (Or.inr ⟨?_, rfl⟩))
    rintro ⟨j, -, h, -⟩
    have h1 := lead_lt hd hq hn j
    rw [h] at h1; omega
  · exact Or.inl ((R.idx_true hd hq hn i i x).2 (Or.inr ⟨fun h => hi h.1, rfl⟩))

theorem idx_lc (b : Bool) (i : Fin p.d) : IsLocallyConstant (R.idx hd hq hn b i) := by
  have h0 : IsLocallyConstant fun x : B.P => fun j => (x ∈ R.Q j : Prop) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h1 : ∀ j, ∀ᶠ y in nhds x, (y ∈ R.Q j ↔ x ∈ R.Q j) := fun j => by
      by_cases h : x ∈ R.Q j
      · filter_upwards [(R.clopen j).2.mem_nhds h] with y hy using ⟨fun _ => h, fun _ => hy⟩
      · filter_upwards [(R.clopen j).1.isOpen_compl.mem_nhds h] with y hy using ⟨fun h' => absurd h' hy, fun h' => absurd h' h⟩
    filter_upwards [Filter.eventually_all.2 h1] with y hy
    exact funext fun j => propext (hy j)
  rw [IsLocallyConstant.iff_eventually_eq] at h0 ⊢
  intro x
  filter_upwards [h0 x] with y hy
  have h2 : ∀ j, (y ∈ R.Q j) = (x ∈ R.Q j) := fun j => congrFun hy j
  cases b
  · rw [idx_false]
    have h3 := (R.idx_false hd hq hn i _ x).1 rfl
    simp only [h2]; exact h3
  · rw [idx_true]
    have h3 := (R.idx_true hd hq hn i _ x).1 rfl
    simp only [h2]; exact h3

/-! ### Formula (5) -/

/-- The value of a reserved piece. -/
noncomputable def small' (R : Reserve p B n) : B.K × (p.Fam → ℚ) := (((n * R.ε : ℚ) : B.K), 0)

open Classical in
theorem count_later (j : Fin p.d) (v : B.K × (p.Fam → ℚ)) : (∑ i : Fin p.d, if n ≤ i.1 ∧ lead hd hq hn i = j then v else 0) = if j.1 < n then (q - 1) • v else 0 := by
  by_cases hj : j.1 < n
  · rw [ite_eq_left hj]
    have h1 : ∀ i : Fin p.d, (if n ≤ i.1 ∧ lead hd hq hn i = j then v else 0) = if grp n i = j.1 then (if i.1 < n then 0 else v) else 0 := fun i => by
      have h2 : lead hd hq hn i = j ↔ grp n i = j.1 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      by_cases h3 : grp n i = j.1
      · rw [ite_eq_left h3]
        by_cases h4 : i.1 < n
        · rw [ite_eq_left h4, ite_eq_right fun h => absurd h.1 (not_le.2 h4)]
        · rw [ite_eq_right h4, ite_eq_left ⟨not_lt.1 h4, h2.2 h3⟩]
      · rw [ite_eq_right h3, ite_eq_right fun h => h3 (h2.1 h.2)]
    rw [Finset.sum_congr rfl fun i _ => h1 i, sum_group hd hj fun i => if i < n then (0 : B.K × (p.Fam → ℚ)) else v]
    have h5 : ∀ x : Fin q, (if j.1 + n * x.1 < n then (0 : B.K × (p.Fam → ℚ)) else v) = v - if x = ⟨0, hq⟩ then v else 0 := fun x => by
      have h6 : j.1 + n * x.1 < n ↔ x = ⟨0, hq⟩ := (lt_iff_first (y := ⟨j.1, hj⟩)).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      by_cases h : x = ⟨0, hq⟩
      · rw [ite_eq_left (h6.2 h), ite_eq_left h, sub_self]
      · rw [ite_eq_right fun h' => h (h6.1 h'), ite_eq_right h, sub_zero]
    rw [Finset.sum_congr rfl fun x _ => h5 x, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [Nat.succ_sub_one, succ_nsmul, add_sub_cancel_right]
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hj ?_
    rw [← h.2]; exact lead_lt hd hq hn i

/-- The coefficient of an arm in the field. -/
theorem coef_mass (hd : p.d = q * n) (hq : 0 < q) (j : Fin p.d) (s : ℤ) :
    ((((bracket p.d + coef n j * s * R.ε : ℚ) : B.K), -(p.d : ℚ) • p.one) : B.K × (p.Fam → ℚ)) =
      layerVal B univ + (s : ℤ) • ((if j.1 < n then (q - 1) • R.small' else 0) - if n ≤ j.1 then R.small' else 0) := by
  have h1 : (p.d : ℚ) = q * n := by exact_mod_cast hd
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [layerVal_univ]
  by_cases hj : j.1 < n
  · rw [ite_eq_left hj, ite_eq_right (not_le.2 hj), sub_zero, coef, ite_eq_left hj, Nat.succ_sub_one]
    refine Prod.ext ?_ ?_
    · change ((bracket p.d + ((p.d : ℤ) - n : ℤ) * s * R.ε : ℚ) : B.K) = (bracket p.d : B.K) + s • (q' • ((n * R.ε : ℚ) : B.K))
      rw [nsmul_eq_mul, zsmul_eq_mul, show ((((p.d : ℤ) - n : ℤ) : ℚ)) = q' * n by push_cast; rw [h1]; push_cast; ring]
      push_cast; ring
    · change _ = -(p.d : ℚ) • p.one + s • (q' • (0 : p.Fam → ℚ))
      rw [smul_zero, smul_zero, add_zero]
  · rw [ite_eq_right hj, ite_eq_left (not_lt.1 hj), zero_sub, coef, ite_eq_right hj]
    refine Prod.ext ?_ ?_
    · change ((bracket p.d + (-(n : ℤ) : ℤ) * s * R.ε : ℚ) : B.K) = (bracket p.d : B.K) + s • (-((n * R.ε : ℚ) : B.K))
      rw [zsmul_eq_mul]
      push_cast; ring
    · change _ = -(p.d : ℚ) • p.one + s • (-(0 : p.Fam → ℚ))
      rw [neg_zero, smul_zero, add_zero]

/-- **Formula (5) for `t = + ε`.** -/
theorem value_true (j : Fin p.d) : ∑ i, layerVal B {x | R.idx hd hq hn true i x = j} = (((bracket p.d + coef n j * R.ε : ℚ) : B.K), -(p.d : ℚ) • p.one) := by
  classical
  have h1 : ∀ i, layerVal B {x | R.idx hd hq hn true i x = j} =
      (if i = j then layerVal B univ else 0) + ((if n ≤ i.1 ∧ lead hd hq hn i = j then R.small' else 0) - if i = j then (if n ≤ j.1 then R.small' else 0) else 0) := fun i => by
    by_cases hi : n ≤ i.1
    · by_cases hij : i = j
      · subst hij
        have h2 : {x | R.idx hd hq hn true i x = i} = (R.Q i)ᶜ := by
          ext x
          rw [mem_ofPred_eq, idx_true]
          constructor
          · rintro (h | h)
            · exact absurd h.2 (lead_ne hd hq hn hi)
            · exact fun hx => h.1 ⟨hi, hx⟩
          · exact fun hx => Or.inr ⟨fun h => hx h.2, rfl⟩
        rw [h2, (layerVal B).compl (R.clopen i), R.value, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right fun h => lead_ne hd hq hn hi h.2, ite_eq_left hi, zero_sub,
          sub_eq_add_neg]; rfl
      · rw [ite_eq_right hij, ite_eq_right hij, sub_zero, zero_add]
        by_cases hl : lead hd hq hn i = j
        · have h2 : {x | R.idx hd hq hn true i x = j} = R.Q i := by
            ext x
            rw [mem_ofPred_eq, idx_true]
            exact ⟨fun h => h.elim (fun h => h.1.2) fun h => absurd h.2 hij, fun h => Or.inl ⟨⟨hi, h⟩, hl⟩⟩
          rw [h2, R.value, ite_eq_left ⟨hi, hl⟩]; rfl
        · have h2 : {x | R.idx hd hq hn true i x = j} = ∅ := by
            refine eq_empty_of_forall_notMem fun x hx => ?_
            rcases (R.idx_true hd hq hn i j x).1 hx with h | h
            · exact hl h.2
            · exact hij h.2
          rw [h2, Charge.empty, ite_eq_right fun h => hl h.2]
    · have h3 : ¬ (n ≤ i.1 ∧ lead hd hq hn i = j) := fun h => hi h.1
      by_cases hij : i = j
      · subst hij
        have h2 : {x | R.idx hd hq hn true i x = i} = univ := eq_univ_of_forall fun x => (R.idx_true hd hq hn i i x).2 (Or.inr ⟨fun h => hi h.1, rfl⟩)
        rw [h2, ite_eq_left rfl, ite_eq_right h3, ite_eq_left rfl, ite_eq_right hi, sub_zero, add_zero]
      · have h2 : {x | R.idx hd hq hn true i x = j} = ∅ := eq_empty_of_forall_notMem fun x hx => by
          rcases (R.idx_true hd hq hn i j x).1 hx with h | h
          · exact hi h.1.1
          · exact hij h.2
        rw [h2, Charge.empty, ite_eq_right hij, ite_eq_right h3, ite_eq_right hij, sub_zero, add_zero]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, Finset.sum_ite_eq' Finset.univ,
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), count_later]
  have h2 := R.coef_mass hd hq j 1
  rw [Int.cast_one, mul_one, one_smul] at h2
  exact h2.symm

/-- **Formula (5) for `t = - ε`.** -/
theorem value_false (j : Fin p.d) : ∑ i, layerVal B {x | R.idx hd hq hn false i x = j} = (((bracket p.d - coef n j * R.ε : ℚ) : B.K), -(p.d : ℚ) • p.one) := by
  classical
  have h1 : ∀ i, layerVal B {x | R.idx hd hq hn false i x = j} =
      (if i = j then layerVal B univ - (∑ j' : Fin p.d, if n ≤ j'.1 ∧ lead hd hq hn j' = i then R.small' else 0) else 0) +
        if lead hd hq hn j = i then (if n ≤ j.1 then R.small' else 0) else 0 := fun i => by
    by_cases hij : i = j
    · subst hij
      have h2 : {x | R.idx hd hq hn false i x = i} = (⋃ j' : {j' : Fin p.d // n ≤ j'.1 ∧ lead hd hq hn j' = i}, R.Q j'.1)ᶜ := by
        ext x
        rw [mem_ofPred_eq, idx_false, mem_compl_iff, mem_iUnion]
        constructor
        · rintro (h | h)
          · exact absurd h.2.1 (lead_ne hd hq hn h.1)
          · rintro ⟨j', hj'⟩; exact h.1 ⟨j'.1, j'.2.1, j'.2.2, hj'⟩
        · intro h
          exact Or.inr ⟨fun ⟨j', h1, h2, h3⟩ => h ⟨⟨j', h1, h2⟩, h3⟩, rfl⟩
      have h3 : layerVal B (⋃ j' : {j' : Fin p.d // n ≤ j'.1 ∧ lead hd hq hn j' = i}, R.Q j'.1) = ∑ j' : Fin p.d, if n ≤ j'.1 ∧ lead hd hq hn j' = i then R.small' else 0 := by
        rw [(layerVal B).iUnion _ (fun j' => R.clopen j'.1) fun a b hab => R.disj fun h => hab (Subtype.ext h), Finset.sum_congr rfl fun j' _ => R.value j'.1,
          ← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter fun j' : Fin p.d => n ≤ j'.1 ∧ lead hd hq hn j' = i) (p := fun j' => n ≤ j'.1 ∧ lead hd hq hn j' = i)
            (fun j' => by simp) fun _ => R.small']; rfl
      have h4 : IsClopen (⋃ j' : {j' : Fin p.d // n ≤ j'.1 ∧ lead hd hq hn j' = i}, R.Q j'.1) := isClopen_iUnion_of_finite fun j' => R.clopen j'.1
      rw [h2, (layerVal B).compl h4, h3, ite_eq_left rfl]
      by_cases hl : lead hd hq hn i = i
      · rw [ite_eq_left hl, ite_eq_right fun h => lead_ne hd hq hn h hl, add_zero]
      · rw [ite_eq_right hl, add_zero]
    · rw [ite_eq_right hij, zero_add]
      by_cases hl : lead hd hq hn j = i ∧ n ≤ j.1
      · have h2 : {x | R.idx hd hq hn false i x = j} = R.Q j := by
          ext x
          rw [mem_ofPred_eq, idx_false]
          exact ⟨fun h => h.elim (fun h => h.2.2) fun h => absurd h.2 hij, fun h => Or.inl ⟨hl.2, hl.1, h⟩⟩
        rw [h2, R.value, ite_eq_left hl.1, ite_eq_left hl.2]; rfl
      · have h2 : {x | R.idx hd hq hn false i x = j} = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => ?_
          rcases (R.idx_false hd hq hn i j x).1 hx with h | h
          · exact hl ⟨h.2.1, h.1⟩
          · exact hij h.2
        rw [h2, Charge.empty]
        by_cases h3 : lead hd hq hn j = i
        · rw [ite_eq_left h3, ite_eq_right fun h => hl ⟨h3, h⟩]
        · rw [ite_eq_right h3]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.sum_ite_eq Finset.univ,
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), count_later]
  have h2 := R.coef_mass hd hq j (-1)
  have h3 : ∀ v : B.K × (p.Fam → ℚ), (-1 : ℤ) • v = -v := fun v => by rw [neg_smul, one_smul]
  rw [show (coef n j * ((-1 : ℤ) : ℚ) * R.ε : ℚ) = -(coef n j * R.ε) by push_cast; ring, ← sub_eq_add_neg, h3] at h2
  rw [h2]; abel

end Reserve

end Paper11
