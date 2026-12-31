import InvariantSampling.ChoicesTokens

/-! §2, finite partition construction for Theorem A. Quotient orbits may
identify many group elements. We retain all of their multiplicities in the
finite alphabet used by a uniform permutation. -/

namespace InvariantSampling.Choices

open Finset
open scoped Classical
noncomputable section

variable {G X : Type*} [Group G]

/-- Right translation of a finite set. -/
def shift (Q : Finset G) (t : G) : Finset G := Q.image (fun a => a * t)

/-- Size of the symmetric difference of Q and its right translate. -/
def boundary (Q : Finset G) (t : G) : ℕ :=
  ((Q ∪ shift Q t) \ (Q ∩ shift Q t)).card

/-- The right Følner criterion, stated with reciprocal integer tolerances. -/
def RightFolner (G : Type*) [Group G] : Prop :=
  ∀ (T : Finset G) (m : ℕ), ∃ Q : Finset G, Q.Nonempty ∧
    ∀ t ∈ T, m * boundary Q t ≤ Q.card

theorem RightFolner.sum_bound (amen : RightFolner G) (T : Finset G) (m : ℕ) :
    ∃ Q : Finset G, Q.Nonempty ∧ m * (∑ t ∈ T, boundary Q t) ≤ Q.card := by
  obtain ⟨Q, hQ, h⟩ := amen T (T.card * m)
  refine ⟨Q, hQ, ?_⟩
  by_cases hT : T.Nonempty
  · apply Nat.le_of_mul_le_mul_left _ hT.card_pos
    rw [← Nat.mul_assoc, mul_sum]
    calc
      _ ≤ ∑ _ ∈ T, Q.card := sum_le_sum h
      _ = _ := by simp
  · simp [not_nonempty_iff_eq_empty.mp hT]


private theorem real_bound {m a b : ℕ} {ε : ℝ} (eps : 1 / ((m : ℝ) + 1) < ε)
    (lim : (m+1) * a ≤ b) (pos : 0 < b) : (a : ℝ) < ε * b := by
  have h : ((m : ℝ) + 1) * a ≤ b := by exact_mod_cast lim
  have h' : (a : ℝ) ≤ 1 / ((m : ℝ) + 1) * b := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact h
  exact lt_of_le_of_lt h' (mul_lt_mul_of_pos_right eps (by exact_mod_cast pos))

/-- The reciprocal integer formulation is equivalent to the right Følner
criterion with a strict inequality and arbitrary positive real tolerance. -/
theorem rightFolner_iff_real :
    RightFolner G ↔ ∀ (T : Finset G) (ε : ℝ), 0 < ε →
      ∃ Q : Finset G, Q.Nonempty ∧ ∀ t ∈ T, (boundary Q t : ℝ) < ε * Q.card := by
  constructor
  · intro h T ε hε
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨Q,hq,lim⟩ := h T (m+1)
    exact ⟨Q,hq,fun t ht => real_bound hm (lim t ht) hq.card_pos⟩
  · intro h T m
    obtain ⟨Q,hq,lim⟩ := h T (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨Q,hq,fun t ht => ?_⟩
    have l := lim t ht
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity), mul_comm] at l
    have bound : (m+1) * boundary Q t < Q.card := by exact_mod_cast l
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) bound.le

/-- The nonempty Følner set in the proof of Theorem A. -/
theorem RightFolner.sum_bound_real (amen : RightFolner G) (T : Finset G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Finset G, Q.Nonempty ∧ (∑ t ∈ T, (boundary Q t : ℝ)) < ε * Q.card := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨Q,hq,lim⟩ := amen.sum_bound T (m+1)
  exact ⟨Q,hq,by simpa using real_bound hm lim hq.card_pos⟩

variable [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableConstSMul G X]

/-- An alphabet indexes partitions by equality of Borel names. Each partition
has one common finite displacement bound. -/
structure Family (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] where
  d : ℕ
  pos : 0 < d
  name : Fin d → X → X
  borel : ∀ a, Measurable (name a)
  moves : Finset G
  bound : ∀ a x y, name a x = name a y → ∃ g ∈ moves, g • x = y

/-- The partitions which separate a point from some tested translate. -/
def Family.bad (p : Family G X) (T : Finset G) (x : X) : Finset (Fin p.d) :=
  univ.filter fun i => ∃ t ∈ T, p.name i x ≠ p.name i (t • x)

theorem Family.borel_bad (p : Family G X) (T : Finset G) (i : Fin p.d) :
    Measurable fun x => i ∈ p.bad T x := by
  have h : (fun x => i ∈ p.bad T x) =
      (fun x => ∃ t : T, p.name i x ≠ p.name i (t.val • x)) := by
    funext x
    simp [bad]
  rw [h]
  exact Measurable.exists fun t =>
    ((p.borel i).eq ((p.borel i).comp (measurable_const_smul t.val))).not

omit [StandardBorelSpace X] in
private theorem name_measurable {n : ℕ} (Q : Finset G) (c : X → Fin n)
    (hc : Measurable c) (pick : (Q → Fin n) → Q) :
    Measurable fun x => (pick (patternOf c Q x)).val • x := by
  have hm : Measurable (patternOf c Q) :=
    measurable_pi_iff.mpr fun a => hc.comp (measurable_const_smul a.val)
  have h : Measurable (fun p : X × (Q → Fin n) => (pick p.2).val • p.1) :=
    measurable_from_prod_countable_left fun f => measurable_const_smul (pick f).val
  exact h.comp (measurable_id.prodMk hm)

omit [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X] in
private theorem count_pair {n k : ℕ} (Q V : Finset G) (hq : Q.Nonempty)
    (hk : V.card < k) (c : X → Fin n) (x : X)
    (sep : ∀ a ∈ V, ∀ b ∈ V, c (a • x) = c (b • x) → a • x = b • x)
    (pick : Equiv.Perm (Token n k) → (Q → Fin n) → Q)
    (hpick : ∀ π f a, a ∈ tokens k Q f →
      (∀ b ∈ tokens k Q f, π a ≤ π b) → f (pick π f) = (ofLex a).1)
    (t : G) (sub : Q ∪ shift Q t ⊆ V) :
    let p := fun π y => (pick π (patternOf c Q y)).val • y
    let B := univ.filter (fun π => p π x ≠ p π (t • x))
    B.card * Q.card ≤ boundary Q t * Fintype.card (Equiv.Perm (Token n k)) := by
  intro p B
  let L := Q ∩ shift Q t
  let U := Q ∪ shift Q t
  have hL : L ⊆ U := fun _ h => mem_union_left _ (mem_inter.mp h).1
  have hQ : Q ⊆ U := subset_union_left
  have hU : U.card < k := lt_of_le_of_lt (card_le_card sub) hk
  have hK : L.card < k := lt_of_le_of_lt (card_le_card hL) hU
  let A := tokens k L (patternOf c L x)
  let Z := tokens k U (patternOf c U x)
  have ac : A.card = L.card := card_tokens _ _ hK
  have zc : Z.card = U.card := card_tokens _ _ hU
  have base := commonWindow (k := k) c x L Q U 1
      (fun a ha => by simpa using (mem_inter.mp ha).1)
      (fun a ha => by simpa using hQ ha)
  rw [one_smul] at base
  have other := commonWindow (k := k) c x L Q U t
      (fun a ha => by
        obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_inter.mp ha).2
        simpa using hb)
      (fun a ha => mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩))
  have hz : Z.Nonempty := card_pos.mp (zc.symm ▸ (hq.mono hQ).card_pos)
  have fails (π) (hπ : π ∈ B) (a) (ha : a ∈ A) (least : ∀ b ∈ Z, π a ≤ π b) :
      False := by
    apply (mem_filter.mp hπ).2
    let g := pick π (patternOf c Q x)
    let h := pick π (patternOf c Q (t • x))
    have same : c (g.val • x) = c (h.val • (t • x)) :=
      (hpick π _ _ (base.1 ha) (fun b hb => least b (base.2 hb))).trans
        (hpick π _ _ (other.1 ha) (fun b hb => least b (other.2 hb))).symm
    rw [← mul_smul] at same
    have hmem : h.val * t ∈ U :=
      mem_union_right _ (mem_image.mpr ⟨h.val,h.property,rfl⟩)
    exact (sep _ (sub (hQ g.property)) _ (sub hmem) same).trans (mul_smul _ _ _)
  have cnt := badOrders A Z (base.1.trans base.2) hz B fails
  rw [ac, zc] at cnt
  unfold boundary
  rw [card_sdiff_of_subset hL]
  exact le_trans (Nat.mul_le_mul_left _ (card_le_card hQ)) cnt

/- Sum the error bound for the individual moves in a finite test. -/
omit [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X] in
private theorem union_bound {P : Type} [Fintype P] (Q T : Finset G) (m : ℕ)
    (hq : Q.Nonempty) (lim : m * (∑ t ∈ T, boundary Q t) ≤ Q.card)
    (p : P → X → X) (x : X)
    (pair : ∀ t ∈ T,
      (univ.filter (fun π => p π x ≠ p π (t • x))).card * Q.card ≤
        boundary Q t * Fintype.card P) :
    let e := Fintype.equivFin P
    let B := univ.filter (fun i => ∃ t ∈ T, p (e.symm i) x ≠ p (e.symm i) (t • x))
    m * B.card ≤ Fintype.card P := by
  intro e B
  let fail (t : G) := univ.filter (fun π => p π x ≠ p π (t • x))
  have sub : B.map e.symm.toEmbedding ⊆ T.biUnion fail := by
    intro π hπ
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hπ
    obtain ⟨t, ht, he⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have cnt := le_trans (card_le_card sub) card_biUnion_le
  rw [card_map] at cnt
  apply Nat.le_of_mul_le_mul_right _ hq.card_pos
  calc
    m * B.card * Q.card ≤ m * ((∑ t ∈ T, (fail t).card) * Q.card) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cnt)
    _ ≤ m * ((∑ t ∈ T, boundary Q t) * Fintype.card P) := by
      rw [sum_mul, sum_mul]
      exact Nat.mul_le_mul_left _ (sum_le_sum pair)
    _ ≤ _ := by
      rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card P)]
      exact Nat.mul_le_mul_right _ lim

/-- Section 2. For every finite test, all but a 1/m fraction of one finite
list of partitions keep the whole test in one cell at each base point. -/
theorem finite_partitions (amen : RightFolner G) (T : Finset G) (ht : 1 ∈ T) (m : ℕ) :
    ∃ p : Family G X, ∀ x : X, m * (p.bad T x).card ≤ p.d := by
  obtain ⟨Q,hq,lim⟩ := amen.sum_bound T m
  let V := T.biUnion (shift Q)
  have sub (t : G) (h : t ∈ T) : shift Q t ⊆ V :=
    fun _ ha => mem_biUnion.mpr ⟨t, h, ha⟩
  have qv : Q ⊆ V := fun a ha =>
    sub 1 ht (mem_image.mpr ⟨a, ha, mul_one _⟩)
  obtain ⟨n,c,hc,sep⟩ := finiteColor (X := X) V
  let k := V.card + 1
  have hk : V.card < k := Nat.lt_succ_self _
  have hqk : Q.card < k := lt_of_le_of_lt (card_le_card qv) hk
  let P := Equiv.Perm (Token n k)
  let e := Fintype.equivFin P
  choose pick hpick using (fun π : P => chooseAddress Q hq hqk π)
  let p (π : P) (x : X) := (pick π (patternOf c Q x)).val • x
  let B := (Q ×ˢ Q).image fun a => a.2⁻¹ * a.1
  have bound (π : P) (x y : X) (h : p π x = p π y) :
      ∃ g ∈ B, g • x = y := by
    let a := pick π (patternOf c Q x)
    let b := pick π (patternOf c Q y)
    refine ⟨_, mem_image.mpr ⟨(a.val,b.val),mem_product.mpr ⟨a.property,b.property⟩,rfl⟩,?_⟩
    change (b.val⁻¹ * a.val) • x = y
    change a.val • x = b.val • y at h
    rw [mul_smul, h, inv_smul_smul]
  let family : Family G X :=
    ⟨Fintype.card P, Fintype.card_pos, fun i => p (e.symm i),
     fun i => name_measurable Q c hc (pick (e.symm i)), B,
     fun i => bound (e.symm i)⟩
  refine ⟨family, fun x => ?_⟩
  exact union_bound Q T m hq lim p x (fun t ht' =>
    count_pair Q V hq hk c x (sep x) pick hpick t (union_subset qv (sub t ht')))

/-- Real-tolerance version of the finite partition claim in Section 2. -/
theorem finite_partitions_real (amen : RightFolner G) (T : Finset G) (ht : 1 ∈ T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Family G X, ∀ x : X, ((p.bad T x).card : ℝ) < ε * p.d := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨p,hp⟩ := finite_partitions (X := X) amen T ht (m+1)
  exact ⟨p,fun x => real_bound hm (hp x) p.pos⟩

end

end InvariantSampling.Choices
