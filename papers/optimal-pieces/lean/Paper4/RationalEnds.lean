import Paper4.Proposition22

/-!
# Paper 4: the optimal count for eventually periodic words (Section 14.1, Corollary 23)
-/

namespace Paper4

open Topology
open scoped Pointwise

section Ladder

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]

/-- The motions of Corollary 23 besides the identity: `a ^ n` for the first copy, and `a ^ i * b * a ^ (-i)`
for the copy `i + 1`, `0 ≤ i < n`. -/
def ladder (a b : Γ) (n : ℕ) : Fin (n + 1) → Γ :=
  Fin.cases (a ^ n) fun i => a ^ (i : ℕ) * b * (a ^ (i : ℕ))⁻¹

/-- The part of `a ^ n • U` outside `U` consists of the levels `a ^ i • (a • U \ U)`, `i < n`. -/
theorem exists_level {a : Γ} {U : Set X} {n : ℕ} {x : X} (h : x ∈ a ^ n • U) (hx : x ∉ U) :
    ∃ i < n, x ∈ a ^ i • (a • U \ U) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul] at h
    exact absurd h hx
  | succ n ih =>
    by_cases h1 : x ∈ a ^ n • U
    · obtain ⟨i, hi, h2⟩ := ih h1
      exact ⟨i, by omega, h2⟩
    · exact ⟨n, by omega, mem_level.2 ⟨h, h1⟩⟩

variable [ContinuousConstSMul Γ X]

/-- **The construction in Corollary 23.** Let four clopen sets partition `X`, and let
`X = Q a ⊔ a • Q a⁻¹ = Q b ⊔ b • Q b⁻¹`. Then for every `n` there is a decomposition into `n + 1` copies with two
clopen pieces for each copy. One piece of each copy is moved by the identity and the other by `ladder a b n`. -/
theorem exists_ladder {a b : Γ} {Q : Bool × Bool → Set X}
    (hQ : IsSolution Set.univ Prod.fst (pairMove fun t => cond t a b) Q) (hc : ∀ i, IsClopen (Q i)) (n : ℕ) :
    ∃ R : Fin (n + 1) × Bool → Set X,
      IsSolution Set.univ Prod.fst (fun i : Fin (n + 1) × Bool => cond i.2 1 (ladder a b n i.1)) R ∧
        ∀ i, IsClopen (R i) := by
  have h5 := hQ.toIsPacking.pair_iff (g := fun t => cond t a b)
  have ha : ∀ y, y ∈ Q (true, true) ↔ a⁻¹ • y ∉ Q (true, false) := h5 true
  have hb : ∀ y, y ∈ Q (false, true) ↔ b⁻¹ • y ∉ Q (false, false) := h5 false
  set U := Q (true, false) with hU
  have hneq : ∀ x i i', x ∈ Q i → i ≠ i' → x ∉ Q i' := fun x i i' h1 h2 h3 => h2 (hQ.disjoint x _ _ h1 h3)
  have haU : ∀ y, y ∈ a • U ↔ y ∉ Q (true, true) := fun y => by
    rw [Set.mem_smul_set_iff_inv_smul_mem, ha, not_not]
  have hUa : U ⊆ a • U := fun y hy => (haU y).2 fun h => hneq y _ _ hy (by simp) h
  -- the gap is `B = Q b ⊔ Q b⁻¹`
  have hB : ∀ y, y ∈ a • U \ U ↔ y ∈ Q (false, true) ∨ y ∈ Q (false, false) := by
    intro y
    rw [Set.mem_diff, haU]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨_ | _, _ | _⟩, hi⟩ := hQ.cover y (Set.mem_univ _)
      · exact Or.inr hi
      · exact Or.inl hi
      · exact absurd hi h2
      · exact absurd hi h1
    · rintro (h1 | h1) <;> exact ⟨hneq y _ _ h1 (by simp), hneq y _ _ h1 (by simp)⟩
  let R : Fin (n + 1) × Bool → Set X := fun i =>
    Fin.cases (motive := fun _ => Set X) (cond i.2 (a ^ n • U)ᶜ U) (fun k => a ^ (k : ℕ) • Q (false, i.2)) i.1
  have hR0 : R (0, true) = (a ^ n • U)ᶜ := rfl
  have hR1 : R (0, false) = U := rfl
  have hRs : ∀ (k : Fin n) b, R (k.succ, b) = a ^ (k : ℕ) • Q (false, b) := fun _ _ => rfl
  have hlevel : ∀ (k : Fin n) b x, x ∈ R (k.succ, b) → x ∈ a ^ (k : ℕ) • (a • U \ U) := by
    intro k b x hx
    rw [hRs] at hx
    refine Set.smul_set_mono (fun y hy => (hB y).2 ?_) hx
    cases b
    · exact Or.inr hy
    · exact Or.inl hy
  have h0 : ∀ k, U ⊆ a ^ k • U := fun k => by
    have h1 := pow_smul_mono hUa (Nat.zero_le k)
    rwa [pow_zero, one_smul] at h1
  have hin : ∀ (k : Fin n) b x, x ∈ R (k.succ, b) → x ∈ a ^ n • U ∧ x ∉ U := by
    intro k b x hx
    have h1 := mem_level.1 (hlevel k b x hx)
    exact ⟨pow_smul_mono hUa k.2 h1.1, fun h2 => h1.2 (h0 _ h2)⟩
  refine ⟨R, ⟨isPacking_of_pairs ?_ ?_, ?_⟩, ?_⟩
  · -- the pieces are disjoint
    rintro x ⟨j, c⟩ ⟨j', c'⟩ h1 h2
    induction j using Fin.cases with
    | zero =>
      induction j' using Fin.cases with
      | zero =>
        cases c <;> cases c'
        · rfl
        · exact absurd (h0 n h1) h2
        · exact absurd (h0 n h2) h1
        · rfl
      | succ k' =>
        have h3 := hin k' c' x h2
        cases c
        · exact absurd h1 h3.2
        · exact absurd h3.1 h1
    | succ k =>
      have h3 := hin k c x h1
      induction j' using Fin.cases with
      | zero =>
        cases c'
        · exact absurd h2 h3.2
        · exact absurd h3.1 h2
      | succ k' =>
        have h4 : k = k' := Fin.ext (level_unique hUa (hlevel k c x h1) (hlevel k' c' x h2))
        subst h4
        rw [hRs, Set.mem_smul_set_iff_inv_smul_mem] at h1 h2
        have h5 := congrArg Prod.snd (hQ.disjoint _ _ _ h1 h2)
        change c = c' at h5
        rw [h5]
  · -- the two pieces of each copy
    intro j y
    induction j using Fin.cases with
    | zero =>
      change y ∉ a ^ n • U ↔ (a ^ n)⁻¹ • y ∉ U
      rw [Set.mem_smul_set_iff_inv_smul_mem]
    | succ k =>
      change y ∈ a ^ (k : ℕ) • Q (false, true) ↔
        (a ^ (k : ℕ) * b * (a ^ (k : ℕ))⁻¹)⁻¹ • y ∉ a ^ (k : ℕ) • Q (false, false)
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem, hb, smul_smul, smul_smul]
      have h6 : (a ^ (k : ℕ))⁻¹ * (a ^ (k : ℕ) * b * (a ^ (k : ℕ))⁻¹)⁻¹ = b⁻¹ * (a ^ (k : ℕ))⁻¹ := by group
      rw [h6]
  · -- the pieces cover
    intro x _
    by_cases h1 : x ∈ a ^ n • U
    · by_cases h2 : x ∈ U
      · exact ⟨(0, false), h2⟩
      · obtain ⟨k, hk, h3⟩ := exists_level h1 h2
        rw [Set.mem_smul_set_iff_inv_smul_mem, hB] at h3
        rcases h3 with h3 | h3
        · exact ⟨(Fin.succ ⟨k, hk⟩, true), Set.mem_smul_set_iff_inv_smul_mem.2 h3⟩
        · exact ⟨(Fin.succ ⟨k, hk⟩, false), Set.mem_smul_set_iff_inv_smul_mem.2 h3⟩
    · exact ⟨(0, true), h1⟩
  · rintro ⟨j, c⟩
    induction j using Fin.cases with
    | zero =>
      cases c
      · exact hc _
      · exact (isClopen_smul (hc _) _).compl
    | succ k => exact isClopen_smul (hc _) _

omit [TopologicalSpace X] [ContinuousConstSMul Γ X] in
/-- If each of `m ≥ 2` copies has only two slots, no piece is empty. -/
theorem nonempty_of_pairs [Nonempty X] {m : ℕ} (hm : 2 ≤ m) {s : Fin m × Bool → Γ} {R : Fin m × Bool → Set X}
    (h : IsSolution Set.univ Prod.fst s R) (i : Fin m × Bool) : (R i).Nonempty := by
  by_contra hempty
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  have h1 := two_le_row h.restrict (fun i => i.2) i.1
  have h2 : Subsingleton {k : {k // (R k).Nonempty} // (k : Fin m × Bool).1 = i.1} := by
    refine ⟨?_⟩
    rintro ⟨⟨⟨j, c⟩, h3⟩, h4⟩ ⟨⟨⟨j', c'⟩, h5⟩, h6⟩
    change j = i.1 at h4
    change j' = i.1 at h6
    have h7 : c ≠ i.2 := fun h8 => hempty (by rw [← Prod.mk.eta (p := i), ← h4, ← h8]; exact h3)
    have h8 : c' ≠ i.2 := fun h8 => hempty (by rw [← Prod.mk.eta (p := i), ← h6, ← h8]; exact h5)
    have key : ∀ c c' d : Bool, c ≠ d → c' ≠ d → c = c' := by decide
    have h9 : c = c' := key c c' _ h7 h8
    have h10 : j = j' := h4.trans h6.symm
    subst h9
    subst h10
    rfl
  have h3 := Finite.card_le_one_iff_subsingleton.2 h2
  omega

end Ladder

/-! ### Eventually periodic words -/

section Periodic

variable {κ : Type*}

/-- The word is infinite and eventually periodic. -/
def Word.IsEventuallyPeriodic (w : Word κ) : Prop :=
  w.IsInfinite ∧ ∃ N p, 0 < p ∧ ∀ n ≥ N, w (n + p) = w n

theorem Word.IsEventuallyPeriodic.push {w : Word κ} (h : w.IsEventuallyPeriodic) (l : κ × Bool) :
    (push l w).IsEventuallyPeriodic := by
  obtain ⟨h1, N, p, hp, h2⟩ := h
  refine ⟨h1.push l, N + 1, p, hp, fun n hn => ?_⟩
  by_cases h3 : w 0 = some (bar l)
  · rw [push_of_eq h3]
    have h4 := h2 (n + 1) (by omega)
    have h5 : n + 1 + p = n + p + 1 := by omega
    rw [h5] at h4
    exact h4
  · rw [push_of_ne h3]
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h4 : n + 1 + p = (n + p) + 1 := by omega
    rw [h4, cons_succ, cons_succ]
    exact h2 n (by omega)

/-- **The set `X_r`** of eventually periodic infinite reduced words, an invariant subset of the boundary. -/
def rationalEnds (κ : Type*) : SubMulAction (FreeGroup κ) (Word κ) where
  carrier := {w | w.IsEventuallyPeriodic}
  smul_mem' g w h := by
    change (g • w).IsEventuallyPeriodic
    induction g using FreeGroup.induction_on generalizing w with
    | one => simpa using h
    | of i =>
      have h1 := Word.IsEventuallyPeriodic.push h (i, true)
      rwa [← Word.smul_letter] at h1
    | inv_of i _ =>
      have h1 := Word.IsEventuallyPeriodic.push h (i, false)
      rwa [← Word.smul_letter] at h1
    | mul g g' hg hg' =>
      rw [mul_smul]
      exact hg _ (hg' _ h)

theorem countable_rationalEnds [Countable κ] : Countable (rationalEnds κ) := by
  have h1 : (rationalEnds κ : Set (Word κ)) ⊆
      ⋃ q : ℕ × ℕ, {w : Word κ | 0 < q.2 ∧ ∀ n ≥ q.1, w (n + q.2) = w n} := by
    rintro w ⟨_, N, p, hp, h⟩
    exact Set.mem_iUnion.2 ⟨(N, p), hp, h⟩
  refine (Set.Countable.mono h1 (Set.countable_iUnion ?_)).to_subtype
  rintro ⟨N, p⟩
  let F : Word κ → Fin (N + p) → Option (κ × Bool) := fun w n => w n
  refine Set.MapsTo.countable_of_injOn (f := F) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    Set.countable_univ
  rintro w ⟨hp, hw⟩ w' ⟨_, hw'⟩ h
  change 0 < p at hp
  change ∀ n ≥ N, w (n + p) = w n at hw
  change ∀ n ≥ N, w' (n + p) = w' n at hw'
  refine Word.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < N + p
    · exact congrFun h ⟨n, hn⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + p := ⟨n - p, by omega⟩
      rw [hw k (by omega), hw' k (by omega)]
      exact ih k (by omega)

/-- The word `a a a …`. -/
def constantWord (i : κ) : Word κ := ⟨fun _ => some (i, true), fun n => ⟨fun h => absurd h (by simp),
  fun l h h' => by
    rw [h] at h'
    exact bar_ne l (Option.some.inj h').symm⟩⟩

theorem constantWord_mem (i : κ) : constantWord i ∈ rationalEnds κ :=
  ⟨fun n => by simp [constantWord], 0, 1, one_pos, fun n _ => rfl⟩

/-- **Corollary 23 (optimal rational-end count).** Let `a` and `b` be two different elements of a countable
basis of a free group, acting on the space of eventually periodic infinite words. For every `m ≥ 2` there is a
decomposition into `m` copies with exactly `2 m` nonempty clopen pieces. The motions are the identity, `a ^ (m - 1)`
and `a ^ i * b * a ^ (-i)` for `0 ≤ i ≤ m - 2`. No decomposition has fewer nonempty pieces, whether they are clopen or not. -/
theorem corollary23 [Countable κ] {a b : κ} (hab : a ≠ b) {m : ℕ} (hm : 2 ≤ m) :
    (∃ (s : Fin m × Bool → FreeGroup κ) (P : Fin m × Bool → Set (rationalEnds κ)),
      IsSolution Set.univ Prod.fst s P ∧ (∀ i, (P i).Nonempty ∧ IsClopen (P i)) ∧
        Set.range s = {1, FreeGroup.of a ^ (m - 1)} ∪
          {g | ∃ i < m - 1, g = FreeGroup.of a ^ i * FreeGroup.of b * (FreeGroup.of a ^ i)⁻¹}) ∧
      ∀ good : Set (rationalEnds κ) → Prop, (∀ A, IsClopen A → good A) →
        minPieces (FreeGroup κ) (Set.univ : Set (rationalEnds κ)) good m = (2 * m : ℕ) := by
  haveI := countable_rationalEnds (κ := κ)
  haveI : Nonempty (rationalEnds κ) := ⟨⟨_, constantWord_mem a⟩⟩
  -- the four sets of words that begin with a given letter
  let c : Bool → κ := fun t => cond t a b
  have hc : Function.Injective c := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact absurd h.symm hab
    · exact absurd h hab
    · rfl
  let P₀ : Bool × Bool → Set (rationalEnds κ) := fun l => {x | (x : Word κ) 0 = some (c l.1, l.2)}
  have hP₀ : IsPacking Set.univ Prod.fst (pairMove fun t => cond t (FreeGroup.of a) (FreeGroup.of b)) P₀ := by
    refine isPacking_of_pairs (g := fun t => cond t (FreeGroup.of a) (FreeGroup.of b)) ?_ ?_
    · rintro x ⟨t, u⟩ ⟨t', u'⟩ h1 h2
      have h3 := Option.some.inj (h1.symm.trans h2)
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      exact Prod.ext (hc h4) h5
    · intro t y
      have h1 : (((cond t (FreeGroup.of a) (FreeGroup.of b))⁻¹ • y : rationalEnds κ) : Word κ) =
          Word.push (c t, false) (y : Word κ) := by
        rw [SubMulAction.val_smul, ← Word.smul_letter]
        cases t <;> rfl
      change (y : Word κ) 0 = some (c t, true) ↔ ((_ : rationalEnds κ) : Word κ) 0 ≠ some (c t, false)
      rw [h1]
      by_cases h2 : (y : Word κ) 0 = some (bar (c t, false))
      · rw [Word.push_of_eq h2]
        refine iff_of_true h2 ?_
        have h3 := (y : Word κ).reduced h2
        rw [bar_bar] at h3
        exact h3
      · rw [Word.push_of_ne h2]
        exact iff_of_false h2 (by simp)
  have hc₀ : ∀ i, IsClopen (P₀ i) := fun i =>
    (Word.isClopen_letter 0 (some (c i.1, i.2))).preimage continuous_subtype_val
  obtain ⟨Q, hQ, hQc⟩ := lemma20 hP₀ hc₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨R, hR, hRc⟩ := exists_ladder hQ hQc n
  refine ⟨⟨_, R, hR, fun i => ⟨nonempty_of_pairs hm hR i, hRc i⟩, ?_⟩, ?_⟩
  · ext g
    simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
      Nat.add_sub_cancel]
    constructor
    · rintro ⟨⟨j, _ | _⟩, rfl⟩
      · induction j using Fin.cases with
        | zero => exact Or.inl (Or.inr rfl)
        | succ k => exact Or.inr ⟨k, k.2, rfl⟩
      · exact Or.inl (Or.inl rfl)
    · rintro ((rfl | rfl) | ⟨i, hi, rfl⟩)
      · exact ⟨(0, true), rfl⟩
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(Fin.succ ⟨i, hi⟩, false), rfl⟩
  · intro good hgood
    refine le_antisymm ?_ (two_mul_le_minPieces hm)
    have h1 := hR.minPieces_le fun i => hgood _ (hRc i)
    rwa [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm] at h1

end Periodic

end Paper4
