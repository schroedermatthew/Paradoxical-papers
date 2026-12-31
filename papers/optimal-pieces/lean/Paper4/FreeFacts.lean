import Mathlib.Data.List.DropRight
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Tactic.Group

/-!
# Paper 4: commuting elements of a free group (Section 4.3)

Mathlib knows that subgroups of free groups are free and that a commutative free group is cyclic. For the other facts
we look at reduced words.
-/

namespace Paper4

open FreeGroup Subgroup

variable {α : Type*}

/-- A commutative subgroup of a free group is cyclic. -/
theorem isCyclic_of_commute {H : Subgroup (FreeGroup α)} (h : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H :=
  IsFreeGroup.isCyclic_iff_isMulCommutative.2 ⟨⟨fun x y => Subtype.ext (h x x.2 y y.2)⟩⟩

/-- The exponent sum of a generator. -/
noncomputable def expSum [DecidableEq α] (a : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun x => if x = a then Multiplicative.ofAdd 1 else 1

theorem expSum_self [DecidableEq α] (a : α) : expSum a (of a) = Multiplicative.ofAdd 1 := by simp [expSum]

theorem expSum_zpow [DecidableEq α] (a : α) (i : ℤ) : expSum a (of a ^ i) = Multiplicative.ofAdd i := by
  rw [map_zpow, expSum_self, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- A reduced word that is a power of the generator `a` contains no other letter. -/
theorem fst_eq_of_mem_zpowers {a : α} {L : List (α × Bool)} (hL : FreeGroup.IsReduced L)
    (h : FreeGroup.mk L ∈ zpowers (of a)) : ∀ t ∈ L, t.1 = a := by
  classical
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 h
  have h1 := congrArg FreeGroup.toWord hn
  rw [toWord_of_zpow, toWord_mk, hL.reduce_eq] at h1
  intro t ht
  rw [← h1] at ht
  rw [(List.mem_replicate.1 ht).2]

/-- A word in the letters `a` and `a⁻¹` is a power of `a`. -/
theorem mk_mem_zpowers {a : α} : ∀ L : List (α × Bool), (∀ t ∈ L, t.1 = a) → FreeGroup.mk L ∈ zpowers (of a)
  | [], _ => one_mem _
  | (b, c) :: L, h => by
    have h1 : b = a := h _ (List.mem_cons_self ..)
    subst h1
    have h2 : FreeGroup.mk ((b, c) :: L) = FreeGroup.mk [(b, c)] * FreeGroup.mk L := by rw [mul_mk]; rfl
    rw [h2]
    refine mul_mem ?_ (mk_mem_zpowers L fun t ht => h t (List.mem_cons_of_mem _ ht))
    cases c
    · exact inv_mem (mem_zpowers (of b))
    · exact mem_zpowers (of b)

/-- If a reduced word neither begins nor ends with `a` or `a⁻¹`, then powers of `a` can be written on both sides of it, and the result
is a reduced word again. -/
theorem toWord_between [DecidableEq α] {a : α} {w : List (α × Bool)} (hw : FreeGroup.IsReduced w) (h0 : w ≠ [])
    (h1 : ∀ t ∈ w.head?, t.1 ≠ a) (h2 : ∀ t ∈ w.getLast?, t.1 ≠ a) (p q : ℤ) :
    (of a ^ p * FreeGroup.mk w * of a ^ q).toWord = (of a ^ p).toWord ++ w ++ (of a ^ q).toWord := by
  have h3 : ∀ (n : ℤ), ∀ t ∈ (of a ^ n).toWord, t.1 = a := fun n =>
    fst_eq_of_mem_zpowers isReduced_toWord (by rw [mk_toWord]; exact zpow_mem (mem_zpowers _) n)
  have hred : FreeGroup.IsReduced ((of a ^ p).toWord ++ w ++ (of a ^ q).toWord) := by
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨isReduced_toWord, hw, fun x hx y hy e => ?_⟩, isReduced_toWord,
      fun x hx y hy e => ?_⟩
    · exact absurd (e.symm.trans (h3 p x (List.mem_of_mem_getLast? hx))) (h1 y hy)
    · rw [List.getLast?_append_of_ne_nil _ h0] at hx
      exact absurd (e.trans (h3 q y (List.mem_of_mem_head? hy))) (h2 x hx)
  conv_lhs => rw [← mk_toWord (x := of a ^ p), ← mk_toWord (x := of a ^ q), mul_mk, mul_mk, toWord_mk, hred.reduce_eq]

/-- An element that is not a power of the generator `a` has the form `a ^ p * w * a ^ q` with a nonempty reduced word `w` that neither
begins nor ends with `a` or `a⁻¹`. -/
theorem exists_between {a : α} {g : FreeGroup α} (hg : g ∉ zpowers (of a)) : ∃ (p q : ℤ) (w : List (α × Bool)),
    g = of a ^ p * FreeGroup.mk w * of a ^ q ∧ FreeGroup.IsReduced w ∧ w ≠ [] ∧ (∀ t ∈ w.head?, t.1 ≠ a) ∧
      ∀ t ∈ w.getLast?, t.1 ≠ a := by
  classical
  let P : α × Bool → Bool := fun t => decide (t.1 = a)
  set L := g.toWord with hL
  set R := L.dropWhile P with hR
  set w := R.rdropWhile P with hw
  have e1 : L.takeWhile P ++ R = L := List.takeWhile_append_dropWhile
  have e2 : w ++ R.rtakeWhile P = R := List.rdropWhile_append_rtakeWhile ..
  have e3 : L.takeWhile P ++ w ++ R.rtakeWhile P = L := by rw [List.append_assoc, e2, e1]
  have h1 : FreeGroup.mk (L.takeWhile P) ∈ zpowers (of a) :=
    mk_mem_zpowers _ fun t ht => of_decide_eq_true (List.mem_takeWhile_imp ht : P t = true)
  have h2 : FreeGroup.mk (R.rtakeWhile P) ∈ zpowers (of a) :=
    mk_mem_zpowers _ fun t ht => of_decide_eq_true (List.mem_rtakeWhile_imp ht : P t = true)
  have e4 : g = FreeGroup.mk (L.takeWhile P) * FreeGroup.mk w * FreeGroup.mk (R.rtakeWhile P) := by
    rw [mul_mk, mul_mk, e3, hL, mk_toWord]
  have h0 : w ≠ [] := by
    intro h
    refine hg ?_
    rw [e4, h, ← one_eq_mk, mul_one]
    exact mul_mem h1 h2
  obtain ⟨p, hp⟩ := mem_zpowers_iff.1 h1
  obtain ⟨q, hq⟩ := mem_zpowers_iff.1 h2
  refine ⟨p, q, w, by rw [hp, hq, ← e4], ?_, h0, fun t ht e => ?_, fun t ht e => ?_⟩
  · have h3 : FreeGroup.IsReduced L := isReduced_toWord
    exact h3.infix ⟨_, _, e3⟩
  · have h3 : t ∈ R.head? := by
      rw [← e2, List.head?_append_of_ne_nil _ h0]
      exact ht
    have h4 := List.head?_dropWhile_not P L
    rw [← hR, h3] at h4
    simp [P, e] at h4
  · have h3 := List.rdropWhile_last_not P R h0
    rw [List.getLast_eq_iff_getLast?_eq_some h0 |>.2 ht] at h3
    exact h3 (decide_eq_true e)

/-- An element that commutes with a nontrivial power of a generator is a power of this generator. -/
theorem mem_zpowers_of_commute_zpow {a : α} {i : ℤ} (hi : i ≠ 0) {g : FreeGroup α}
    (h : g * of a ^ i = of a ^ i * g) : g ∈ zpowers (of a) := by
  classical
  by_contra hg
  obtain ⟨p, q, w, rfl, hw, h0, h1, h2⟩ := exists_between hg
  -- two reduced words for the same element
  have h3 : of a ^ p * FreeGroup.mk w * of a ^ (q + i) = of a ^ (i + p) * FreeGroup.mk w * of a ^ q := by
    rw [zpow_add, zpow_add, ← mul_assoc, h]
    group
  have h4 := congrArg FreeGroup.toWord h3
  rw [toWord_between hw h0 h1 h2, toWord_between hw h0 h1 h2, List.append_assoc, List.append_assoc] at h4
  -- they begin with different powers of `a`
  let P : α × Bool → Bool := fun t => decide (t.1 = a)
  have h5 : ∀ (n : ℤ) (l : List (α × Bool)), ((of a ^ n).toWord ++ (w ++ l)).takeWhile P = (of a ^ n).toWord := by
    intro n l
    obtain ⟨t, w', rfl⟩ := List.exists_cons_of_ne_nil h0
    rw [List.takeWhile_append_of_pos fun s hs => decide_eq_true (fst_eq_of_mem_zpowers isReduced_toWord
      (by rw [mk_toWord]; exact zpow_mem (mem_zpowers _) n) s hs), List.cons_append, List.takeWhile_cons_of_neg, List.append_nil]
    exact fun h6 => h1 t (by simp) (of_decide_eq_true h6)
  have h6 := congrArg (List.takeWhile P) h4
  rw [h5, h5] at h6
  have h7 := congrArg (expSum a) (toWord_injective h6)
  rw [expSum_zpow, expSum_zpow] at h7
  have h8 : p = i + p := Multiplicative.ofAdd.injective h7
  omega

/-- If a generator commutes with a conjugate of one of its nontrivial powers, the conjugating element is a power
of the generator. -/
theorem mem_zpowers_of_commute_conj {a : α} {i : ℤ} (hi : i ≠ 0) {g : FreeGroup α}
    (h : of a * (g * of a ^ i * g⁻¹) = g * of a ^ i * g⁻¹ * of a) : g ∈ zpowers (of a) := by
  classical
  obtain ⟨l, hl⟩ := mem_zpowers_iff.1 (commute_of_iff.1 h)
  have h1 := congrArg (expSum a) hl
  rw [expSum_zpow, _root_.map_mul, _root_.map_mul, _root_.map_inv, expSum_zpow, mul_right_comm, mul_inv_cancel,
    one_mul] at h1
  have h2 : l = i := Multiplicative.ofAdd.injective h1
  subst h2
  exact mem_zpowers_of_commute_zpow hi (mul_inv_eq_iff_eq_mul.1 hl.symm)

end Paper4
