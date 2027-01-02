import Weiss.AlphabetSpec

/-! # Varying choices over a finite alphabet

This is the binary tree reduction of Lemma 3.2. At a level with `r` nodes
per name there are `Q * r` possible positions but at most `m * r` active
positions at any point. The constants in the binary hypotheses therefore
do not depend on the size of the pool or the size of the alphabet.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset FOne

namespace Weiss
namespace Alphabet

/- The telescoping estimate and the growth bound adapt the private numerical
lemmas in FOne/Tree.lean to the prescribed denominator k. -/

private def precision (k j : ℕ) : ℕ := 2 * k * (j + 1) * (j + 2)

private def loss (k j : ℕ) : ℝ :=
  1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ) * ((j : ℝ) + 1))

private theorem loss_zero (k : ℕ) : loss k 0 = 1 / (k : ℝ) := by
  simp only [loss, Nat.cast_zero, zero_add, mul_one, div_mul_eq_div_div]
  ring

private theorem loss_step {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    loss k j = loss k (j + 1) + 1 / (precision k j : ℝ) := by
  have : 0 < k := hk
  unfold loss precision
  push_cast
  field_simp
  ring

private theorem growth (k p : ℕ) :
    ∃ D : ℕ, ∀ j : ℕ, precision k j ^ p ≤ D * 2 ^ j := by
  obtain ⟨b, hb⟩ :=
    (tendsto_pow_const_div_const_pow_of_one_lt (2 * p) (by norm_num : (1 : ℝ) < 2)).bddAbove_range
  obtain ⟨M, hM⟩ := exists_nat_gt b
  have h (n : ℕ) : n ^ (2 * p) ≤ M * 2 ^ n := by
    have hq : (n : ℝ) ^ (2 * p) / 2 ^ n ≤ M :=
      (hb (Set.mem_range_self n)).trans hM.le
    exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hq
  refine ⟨(2 * k) ^ p * M * 4, fun j => ?_⟩
  calc
    precision k j ^ p ≤ (2 * k * (j + 2) ^ 2) ^ p := by
      apply Nat.pow_le_pow_left
      rw [precision, sq, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ = (2 * k) ^ p * (j + 2) ^ (2 * p) := by rw [Nat.mul_pow, pow_mul]
    _ ≤ (2 * k) ^ p * (M * 2 ^ (j + 2)) := Nat.mul_le_mul_left _ (h _)
    _ = (2 * k) ^ p * M * 4 * 2 ^ j := by rw [pow_add]; ring

variable {X : Type*} {Ω : Type} [Fintype Ω] {Q m k r : ℕ}
    {A : X → Fin Q → Ω → Prop} {E : X → X → Prop}

private def score (A : X → Fin Q → Ω → Prop) (x : X) : ℝ :=
  ∑ i, ((univ.filter (A x i)).card : ℝ) / (Fintype.card Ω : ℝ)

private def Active (A : X → Fin Q → Ω → Prop) (m : ℕ) : Prop :=
  ∀ x, (univ.filter (fun i => ∃ b, A x i b)).card ≤ m

private theorem sum_ind {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P] :
    ∑ i, ind (P i) = ((univ.filter P).card : ℝ) := by
  rw [natCast_card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [ind, h]

private theorem score_le (ha : Active A m) (x : X) : score A x ≤ (m : ℝ) := by
  calc
    score A x ≤ ∑ i, ind (∃ b, A x i b) := by
      apply sum_le_sum
      intro i _
      by_cases h : ∃ b, A x i b
      · rw [ind, if_pos h]
        apply div_le_one_of_le₀ _ (by positivity)
        exact_mod_cast (card_filter_le univ (A x i)).trans_eq card_univ
      · push Not at h
        simp [h, ind]
    _ = ((univ.filter (fun i => ∃ b, A x i b)).card : ℝ) := sum_ind _
    _ ≤ m := by exact_mod_cast ha x

private theorem score_mul [Nonempty Ω] (A : X → Fin Q → Ω → Prop) (x : X) :
    (Fintype.card Ω : ℝ) * score A x = ∑ i, ((univ.filter (A x i)).card : ℝ) := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  rw [score, mul_sum]
  exact sum_congr rfl fun _ _ => mul_div_cancel₀ _ h

variable [MeasurableSpace X]

/-- A level of width r in each tree. A value is stored even at vacant
positions, with acceptability and agreement required only on occupied ones. -/
private def Layer (E : X → X → Prop) (A : X → Fin Q → Ω → Prop) (m r : ℕ) (δ : ℝ) : Prop :=
  ∃ (B : X → Fin Q × Fin r → Prop) (z : X → Fin Q × Fin r → Ω),
    (∀ t, MeasurableSet {x | B x t}) ∧
    (∀ t a, MeasurableSet {x | z x t = a}) ∧
    (∀ x t, B x t → A x t.1 (z x t)) ∧
    (∀ x y, E x y → ∀ t, B x t → B y t → z x t = z y t) ∧
    ∀ x, (r : ℝ) * (score A x - m * δ) ≤ ∑ t, ind (B x t)

/-- Repeat the alphabet r times and leave t vacant places. The unused part
costs at most t times the number of active names in the unnormalized sum. -/
private theorem leaves [Nonempty Ω] (ha : Active A m)
    (hm : ∀ i b, MeasurableSet {x | A x i b}) {N t : ℕ} {δ : ℝ}
    (hn : r * Fintype.card Ω + t = N) (ht : (t : ℝ) ≤ N * δ) :
    Layer E A m N δ := by
  let I := (Fin r × Ω) ⊕ Fin t
  let e : Fin N ≃ I := Fintype.equivOfCardEq (by simp [I, hn])
  let D (x : X) (i : Fin Q) : I → Prop :=
    Sum.elim (fun z => A x i z.2) (fun _ => False)
  let val : I → Ω := Sum.elim Prod.snd (fun _ => Classical.ofNonempty)
  refine ⟨fun x z => D x z.1 (e z.2), fun _ z => val (e z.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only
    cases e z.2 with
    | inl a => exact hm z.1 a.2
    | inr _ => exact MeasurableSet.const False
  · exact fun _ _ => MeasurableSet.const _
  · intro x z
    dsimp only
    cases e z.2 with
    | inl _ => exact id
    | inr _ => exact False.elim
  · exact fun _ _ _ _ _ _ => rfl
  · intro x
    have count (i : Fin Q) :
        (∑ j, ind (D x i (e j))) = (r : ℝ) * ((univ.filter (A x i)).card : ℝ) := by
      rw [e.sum_comp (fun z => ind (D x i z)), Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [D, Sum.elim_inl, Sum.elim_inr, show ind False = 0 by simp [ind],
        sum_const_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_ind]
    dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [count]
    rw [← mul_sum, ← score_mul]
    have hn' : (r : ℝ) * Fintype.card Ω + t = N := by exact_mod_cast hn
    linarith only [congrArg (fun z => z * score A x) hn',
      mul_le_mul_of_nonneg_left (score_le ha x) (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)]

private theorem start [Nonempty Ω] (hk : 1 ≤ k) (ha : Active A m)
    (hm : ∀ i b, MeasurableSet {x | A x i b}) :
    ∃ j, Layer E A m (2 ^ j) (loss k j) := by
  let a := Fintype.card Ω
  let j := Nat.clog 2 (2 * k * a)
  let N := 2 ^ j
  have hN : 2 * k * a ≤ N := Nat.le_pow_clog (by decide) _
  refine ⟨j, leaves (r := N / a) (t := N % a) ha hm ?_ ?_⟩
  · rw [Nat.mul_comm]
    exact Nat.div_add_mod N a
  · have ht : (↑(N % a) : ℝ) ≤ a := by
      exact_mod_cast (Nat.mod_lt N (show 0 < a from Fintype.card_pos)).le
    have hk' : 0 < k := hk
    have hal : (a : ℝ) ≤ (N : ℝ) * (1 / (2 * (k : ℝ))) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast hN
    exact ht.trans (hal.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg N)))

omit [Fintype Ω] in
/-- Selecting a child by a measurable bit preserves measurable value fibers.
No measurable space on the alphabet is required. -/
private theorem bit_fiber {I : Type} {z : X → I → Ω} {c : X → Bool}
    (hz : ∀ i a, MeasurableSet {x | z x i = a}) (hc : Measurable c)
    (f : Bool → I) (a : Ω) : MeasurableSet {x | z x (f (c x)) = a} := by
  have eq : {x | z x (f (c x)) = a} = ⋃ b : Bool, {x | c x = b} ∩ {x | z x (f b) = a} := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun b =>
    (measurableSet_eq_fun hc measurable_const).inter (hz (f b) a)

/-- Pair the two children of each parent within its own name. If both
endpoints occupy a parent, their bits select the very same child. -/
private theorem merge {δ : ℝ} (ha : Active A m)
    (pick : VaryPick E (Q * r) (m * r) k) (children : Layer E A m (r * 2) δ) :
    Layer E A m r (δ + 1 / (k : ℝ)) := by
  obtain ⟨D, z, hD, hz, valid, agree, count⟩ := children
  let e : Fin (Q * r) ≃ Fin Q × Fin r := Fintype.equivOfCardEq (by simp)
  let pair : Fin r × Bool ≃ Fin (r * 2) := Fintype.equivOfCardEq (by simp)
  let g : Fin (Q * r) × Bool ≃ Fin Q × Fin (r * 2) :=
    ((e.prodCongr (Equiv.refl Bool)).trans (Equiv.prodAssoc _ _ _)).trans
      ((Equiv.refl (Fin Q)).prodCongr pair)
  have hname (i : Fin (Q * r)) (b : Bool) : (g (i, b)).1 = (e i).1 := rfl
  let P (x : X) (i : Fin (Q * r)) (b : Bool) := D x (g (i, b))
  have active (x : X) : (univ.filter (fun i => ∃ b, P x i b)).card ≤ m * r := by
    let U := univ.filter (fun i => ∃ a, A x i a)
    apply le_trans (b := (U ×ˢ (univ : Finset (Fin r))).card)
    · refine card_le_card_of_injOn e ?_ e.injective.injOn
      intro i hi
      obtain ⟨b, hb⟩ := (mem_filter.mp hi).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
      exact ⟨_, valid x (g (i, b)) hb⟩
    · rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right r (ha x)
  obtain ⟨B, c, hB, hc, allowed, same, mass⟩ :=
    pick P (fun i b => hD (g (i, b))) active
  refine ⟨fun x t => B x (e.symm t), fun x t => z x (g (e.symm t, c x (e.symm t))),
    fun t => hB (e.symm t), ?_, ?_, ?_, ?_⟩
  · exact fun t a => bit_fiber hz (hc (e.symm t)) (fun b => g (e.symm t, b)) a
  · intro x t ht
    have h := valid x _ (allowed x (e.symm t) ht)
    rw [hname, e.apply_symm_apply] at h
    exact h
  · intro x y hxy t hx hy
    dsimp only
    have h := allowed x (e.symm t) hx
    rw [same x y hxy _ hx hy] at h ⊢
    exact agree x y hxy _ h (allowed y _ hy)
  · intro x
    have total :
        ∑ i, (ind (P x i false) + ind (P x i true)) = ∑ t, ind (D x t) := by
      rw [← g.sum_comp (fun t => ind (D x t)), Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]
    have hm := mass x
    rw [total] at hm
    dsimp only
    rw [e.symm.sum_comp (fun i => ind (B x i))]
    apply le_of_add_le_add_right (a := (↑(m * r) : ℝ) / k)
    calc
      (r : ℝ) * (score A x - m * (δ + 1 / (k : ℝ))) + (↑(m * r) : ℝ) / k =
          (↑(r * 2) : ℝ) * (score A x - m * δ) / 2 := by push_cast; ring
      _ ≤ (∑ t, ind (D x t)) / 2 := div_le_div_of_nonneg_right (count x) (by norm_num)
      _ ≤ _ := hm

private theorem descend (hk : 1 ≤ k) (ha : Active A m)
    (picks : ∀ j, VaryPick E (Q * 2 ^ j) (m * 2 ^ j) (precision k j))
    (j : ℕ) (level : Layer E A m (2 ^ j) (loss k j)) :
    Layer E A m 1 (loss k 0) := by
  induction j with
  | zero => simpa using level
  | succ j ih =>
    rw [pow_succ] at level
    apply ih
    rw [loss_step hk j]
    exact merge ha (picks j) level

private theorem manyPick (hk : 1 ≤ k)
    (picks : ∀ j, VaryPick E (Q * 2 ^ j) (m * 2 ^ j) (precision k j)) :
    ManyPick E Q m k := by
  intro Ω _ _ A hm ha
  obtain ⟨j, level⟩ := start (E := E) hk ha hm
  obtain ⟨B, z, hB, hz, valid, agree, count⟩ := descend hk ha picks j level
  refine ⟨fun x i => B x (i, 0), fun x i => z x (i, 0), fun i => hB (i, 0),
    fun i => hz (i, 0), fun x i => valid x (i, 0), fun x y hxy i => agree x y hxy (i, 0), ?_⟩
  intro x
  have h := count x
  rw [loss_zero, Nat.cast_one, one_mul, ← mul_div_assoc, mul_one, Fintype.sum_prod_type] at h
  simp only [Fin.sum_univ_one] at h
  exact sub_le_iff_le_add.mp h

end Alphabet

open Alphabet in
/-- A polynomial varying binary choice bound implies the finite alphabet
bound at the same exponent in the bit length of the move set. -/
theorem manySupply_of_varyPick {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    (e p C : ℕ)
    (pick : ∀ (S : Finset G) (d Q m k : ℕ), SymmMoves S → 1 ≤ d → S.card ≤ 2 ^ d →
      1 ≤ k → C * d ^ e * k ^ p ≤ m → VaryPick (Adj S : X → X → Prop) Q m k) :
    ManySupply G X e := by
  intro k hk
  obtain ⟨D, bound⟩ := growth k p
  refine ⟨C * D + 1, Nat.succ_pos _, ?_⟩
  intro S d Q m hS hd hcard hm
  apply manyPick hk
  intro j
  apply pick S d _ _ _ hS hd hcard
  · have : 0 < k := hk
    unfold precision
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · calc
      C * d ^ e * precision k j ^ p ≤ C * d ^ e * (D * 2 ^ j) :=
        Nat.mul_le_mul_left _ (bound j)
      _ = C * D * d ^ e * 2 ^ j := by ring
      _ ≤ m * 2 ^ j := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right _ (Nat.le_succ (C * D))).trans hm)

end Weiss
