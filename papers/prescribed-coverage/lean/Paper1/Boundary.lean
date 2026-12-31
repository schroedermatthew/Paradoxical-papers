import Paper1.FreePieces

/-!
# Paper 1: the boundary of the free group on two letters (Section 6.5)

A point of the boundary is an infinite reduced word. A group element acts by prepending its reduced word
and canceling. `cancellation` is the description of `g • x = y` in the text: a prefix of `x` is replaced
by a prefix of `y`, the tails agree, and the lengths of the two prefixes add up to the length of `g`.
-/

namespace Paper1

open Topology TopologicalSpace

/-- A letter is a generator with a sign, `true` for the generator and `false` for its inverse. -/
abbrev Letter := Bool × Bool

/-- The inverse letter. -/
def bar (l : Letter) : Letter := (l.1, !l.2)

theorem bar_bar (l : Letter) : bar (bar l) = l := by
  unfold bar
  rw [Bool.not_not]

/-- Two letters exclude at most two of the four letters, so any two letters can be connected. -/
theorem exists_letter : ∀ l l' : Letter, ∃ m : Letter, l ≠ bar m ∧ m ≠ bar l' := by decide

theorem mk_bar (l : Letter) : FreeGroup.mk [bar l] = (FreeGroup.mk [l])⁻¹ := rfl

/-- **The boundary of the free group**: the infinite words without consecutive inverse letters. -/
def Boundary : Type := {x : ℕ → Letter // ∀ n, x (n + 1) ≠ bar (x n)}

namespace Boundary

instance : CoeFun Boundary fun _ => ℕ → Letter := ⟨Subtype.val⟩

theorem ext {x y : Boundary} (h : ∀ n, x n = y n) : x = y := Subtype.ext (funext h)

theorem reduced (x : Boundary) (n : ℕ) : x (n + 1) ≠ bar (x n) := x.2 n

/-! ### Topology -/

instance : TopologicalSpace Boundary := instTopologicalSpaceSubtype

theorem continuous_letter (n : ℕ) : Continuous fun x : Boundary => x n :=
  (continuous_apply n).comp continuous_subtype_val

theorem isClosedEmbedding_val : IsClosedEmbedding (Subtype.val : Boundary → ℕ → Letter) := by
  have h : IsClosed {x : ℕ → Letter | ∀ n, x (n + 1) ≠ bar (x n)} := by
    have e : {x : ℕ → Letter | ∀ n, x (n + 1) ≠ bar (x n)} =
        ⋂ n, (fun x : ℕ → Letter => (x (n + 1), x n)) ⁻¹' {p | p.1 ≠ bar p.2} := by
      ext x
      simp
    rw [e]
    refine isClosed_iInter fun n => IsClosed.preimage ?_ (isClosed_discrete _)
    exact (continuous_apply (n + 1)).prodMk (continuous_apply n)
  exact h.isClosedEmbedding_subtypeVal

instance : CompactSpace Boundary := isClosedEmbedding_val.compactSpace
instance : MetrizableSpace Boundary := isClosedEmbedding_val.isEmbedding.metrizableSpace
instance : PolishSpace Boundary := isClosedEmbedding_val.polishSpace
instance : ZeroDimensionalSpace Boundary :=
  inferInstanceAs (ZeroDimensionalSpace {x : ℕ → Letter // ∀ n, x (n + 1) ≠ bar (x n)})

/-- A neighborhood contains all words with the same long prefix. -/
theorem exists_prefix_subset {U : Set Boundary} (hU : IsOpen U) {x : Boundary} (hx : x ∈ U) :
    ∃ n, ∀ y : Boundary, (∀ k < n, y k = x k) → y ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hV x.1 hx
  refine ⟨I.sup id + 1, fun y hy => h2 fun i hi => ?_⟩
  rw [hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.1 hi)))]
  exact (h1 i (Finset.mem_coe.1 hi)).2

/-! ### The action of a letter -/

/-- Prepend the letter `l`, or cancel the first letter if it is the inverse of `l`. -/
def push (l : Letter) (x : Boundary) : Boundary :=
  ⟨fun n => if x 0 = bar l then x (n + 1) else
    match n with
    | 0 => l
    | k + 1 => x k, by
    intro n
    by_cases h : x 0 = bar l
    · simp only [if_pos h]
      exact x.reduced (n + 1)
    · simp only [if_neg h]
      cases n with
      | zero => exact h
      | succ k => exact x.reduced k⟩

theorem push_cancel {l : Letter} {x : Boundary} (h : x 0 = bar l) (n : ℕ) :
    push l x n = x (n + 1) := if_pos h

theorem push_zero {l : Letter} {x : Boundary} (h : x 0 ≠ bar l) : push l x 0 = l := if_neg h

theorem push_succ {l : Letter} {x : Boundary} (h : x 0 ≠ bar l) (n : ℕ) :
    push l x (n + 1) = x n := if_neg h

theorem push_bar_push (l : Letter) (x : Boundary) : push (bar l) (push l x) = x := by
  by_cases h : x 0 = bar l
  · have h1 : push l x 0 ≠ bar (bar l) := by
      rw [push_cancel h, ← h]
      exact x.reduced 0
    refine ext fun n => ?_
    cases n with
    | zero => rw [push_zero h1, h]
    | succ k => rw [push_succ h1, push_cancel h]
  · have h1 : push l x 0 = bar (bar l) := by rw [push_zero h, bar_bar]
    exact ext fun n => by rw [push_cancel h1, push_succ h]

theorem continuous_push (l : Letter) : Continuous (push l) := by
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  have h1 : Continuous fun x : Boundary => (match n with
      | 0 => l
      | k + 1 => x k : Letter) := by
    cases n with
    | zero => exact continuous_const
    | succ k => exact continuous_letter k
  have h2 : Continuous fun p : Letter × Letter × Letter => if p.1 = bar l then p.2.1 else p.2.2 :=
    continuous_of_discreteTopology
  exact h2.comp ((continuous_letter 0).prodMk ((continuous_letter (n + 1)).prodMk h1))

/-! ### The action of the group -/

/-- The homeomorphism of a generator. -/
def letterHomeo (i : Bool) : Boundary ≃ₜ Boundary where
  toFun := push (i, true)
  invFun := push (i, false)
  left_inv := push_bar_push (i, true)
  right_inv := push_bar_push (i, false)
  continuous_toFun := continuous_push _
  continuous_invFun := continuous_push _

/-- The action as a homomorphism. -/
def actHom : FreeGroup Bool →* (Boundary ≃ₜ Boundary) := FreeGroup.lift letterHomeo

/-- **The free group acts on its boundary** by prepending and canceling. -/
instance : MulAction (FreeGroup Bool) Boundary where
  smul g x := actHom g x
  one_smul x := by
    change actHom 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change actHom (g * h) x = actHom g (actHom h x)
    rw [map_mul]
    rfl

instance : ContinuousConstSMul (FreeGroup Bool) Boundary := ⟨fun g => (actHom g).continuous⟩

theorem smul_letter (l : Letter) (x : Boundary) : FreeGroup.mk [l] • x = push l x := by
  obtain ⟨i, _ | _⟩ := l
  · change actHom (FreeGroup.of i)⁻¹ x = push (i, false) x
    rw [map_inv, actHom, FreeGroup.lift_apply_of]
    rfl
  · change actHom (FreeGroup.of i) x = push (i, true) x
    rw [actHom, FreeGroup.lift_apply_of]
    rfl

/-! ### Prefixes and cancellation -/

/-- The group element of the first `n` letters. -/
def pre (x : ℕ → Letter) : ℕ → FreeGroup Bool
  | 0 => 1
  | n + 1 => pre x n * FreeGroup.mk [x n]

theorem pre_succ' (x : ℕ → Letter) (n : ℕ) :
    pre x (n + 1) = FreeGroup.mk [x 0] * pre (fun k => x (k + 1)) n := by
  induction n with
  | zero => simp only [pre, one_mul, mul_one]
  | succ n ih =>
    rw [pre, ih, mul_assoc]
    rfl

theorem pre_congr {x y : ℕ → Letter} {n : ℕ} (h : ∀ k < n, x k = y k) : pre x n = pre y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pre, pre, ih fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

/-- The cancellation lemma for a word that need not be reduced. -/
theorem exists_tails (w : List Letter) (x : Boundary) : ∃ c d, c + d ≤ w.length ∧
    FreeGroup.mk w = pre (FreeGroup.mk w • x : Boundary) d * (pre x c)⁻¹ ∧
      ∀ k, (FreeGroup.mk w • x) (d + k) = x (c + k) := by
  induction w with
  | nil =>
    refine ⟨0, 0, le_rfl, by simp [pre, FreeGroup.one_eq_mk], fun k => ?_⟩
    have h1 : FreeGroup.mk ([] : List Letter) • x = x := one_smul _ x
    rw [h1]
  | cons l w ih =>
    obtain ⟨c, d, h1, h2, h3⟩ := ih
    have hmk : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hy : FreeGroup.mk (l :: w) • x = push l (FreeGroup.mk w • x) := by
      rw [hmk, mul_smul, smul_letter]
    set y : Boundary := FreeGroup.mk w • x with hydef
    rw [hy]
    by_cases hc : y 0 = bar l
    · have htail : (push l y : ℕ → Letter) = fun k => y (k + 1) := funext (push_cancel hc)
      cases d with
      | zero =>
        refine ⟨c + 1, 0, by simp only [List.length_cons]; omega, ?_, fun k => ?_⟩
        · have h4 : x c = bar l := by
            have h5 := h3 0
            simp only [Nat.add_zero] at h5
            rw [← h5, hc]
          rw [hmk, h2]
          simp only [pre, one_mul, mul_inv_rev, h4, mk_bar, inv_inv]
        · have h4 := h3 (k + 1)
          rw [push_cancel hc, show 0 + k + 1 = 0 + (k + 1) by omega, h4]
          exact congrArg x (by omega)
      | succ e =>
        refine ⟨c, e, by simp only [List.length_cons]; omega, ?_, fun k => ?_⟩
        · rw [hmk, h2, pre_succ', hc, mk_bar, htail, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
            one_mul]
        · rw [push_cancel hc, ← h3 k]
          exact congrArg y (by omega)
    · have htail : (fun k => push l y (k + 1)) = fun k => y k := funext (push_succ hc)
      refine ⟨c, d + 1, by simp only [List.length_cons]; omega, ?_, fun k => ?_⟩
      · rw [pre_succ', htail, push_zero hc, hmk, h2, mul_assoc]
      · rw [← h3 k, show d + 1 + k = d + k + 1 by omega, push_succ hc]

/-- The product of the first `n` letters has length at most `n`. -/
theorem norm_pre_le (x : ℕ → Letter) (n : ℕ) : (pre x n).norm ≤ n := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    have h1 : (FreeGroup.mk [x n]).norm ≤ 1 := FreeGroup.norm_mk_le
    exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add ih h1)

/-- **Cancellation** (Section 6.5). The element `g` takes `x` to `y` by replacing a prefix `A` of `x` with
a prefix `B` of `y`. The tails agree, `g = B A⁻¹`, and this product is reduced: `|g| = |A| + |B|`. -/
theorem cancellation (g : FreeGroup Bool) (x : Boundary) : ∃ c d, g.norm = c + d ∧
    g = pre (g • x : Boundary) d * (pre x c)⁻¹ ∧ ∀ k, (g • x) (d + k) = x (c + k) := by
  obtain ⟨c, d, h1, h2, h3⟩ := exists_tails g.toWord x
  rw [FreeGroup.mk_toWord] at h2 h3
  refine ⟨c, d, le_antisymm ?_ h1, h2, h3⟩
  calc g.norm = (pre (g • x : Boundary) d * (pre x c)⁻¹).norm := congrArg FreeGroup.norm h2
    _ ≤ (pre (g • x : Boundary) d).norm + ((pre x c)⁻¹).norm := FreeGroup.norm_mul_le _ _
    _ ≤ d + c := by
        rw [FreeGroup.norm_inv_eq]
        exact Nat.add_le_add (norm_pre_le _ _) (norm_pre_le _ _)
    _ = c + d := Nat.add_comm _ _

/-- The word without its first `n` letters. -/
def drop (n : ℕ) (x : Boundary) : Boundary := ⟨fun k => x (n + k), fun k => x.reduced (n + k)⟩

theorem pre_smul_drop (x : Boundary) (n : ℕ) : pre x n • drop n x = x := by
  induction n with
  | zero =>
    have h1 : drop 0 x = x := ext fun k => congrArg x (Nat.zero_add k)
    rw [pre, one_smul, h1]
  | succ n ih =>
    have h1 : FreeGroup.mk [x n] • drop (n + 1) x = drop n x := by
      have h2 : drop (n + 1) x 0 ≠ bar (x n) := x.reduced n
      rw [smul_letter]
      refine ext fun k => ?_
      cases k with
      | zero => exact push_zero h2
      | succ k =>
        rw [push_succ h2]
        exact congrArg x (by omega)
    rw [pre, mul_smul, h1, ih]

theorem inv_pre_smul_self (x : Boundary) (n : ℕ) : (pre x n)⁻¹ • x = drop n x := by
  rw [inv_smul_eq_iff, pre_smul_drop]

/-- **Cancellation of the common prefix.** If `x` and `y` differ for the first time at position `d`, and
`n > d`, then the inverse of the prefix of length `n` of `x` cancels only the first `d` letters of `y`. So
the product begins with the inverse letters of `x`, read backwards from position `n - 1`. -/
theorem inv_pre_smul {x y : Boundary} {d : ℕ} (h : ∀ k < d, x k = y k) (hd : x d ≠ y d) {n : ℕ}
    (hn : d < n) : ∀ k, k < n - d → ((pre x n)⁻¹ • y : Boundary) k = bar (x (n - 1 - k)) := by
  have step : ∀ n, (pre x (n + 1))⁻¹ • y = push (bar (x n)) ((pre x n)⁻¹ • y) := fun n => by
    rw [pre, mul_inv_rev, mul_smul, ← mk_bar, smul_letter]
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hk
    obtain rfl : k = 0 := by omega
    have h1 : (pre x d)⁻¹ • y = drop d y := by
      rw [pre_congr h, inv_pre_smul_self]
    have h2 : (drop d y : Boundary) 0 ≠ bar (bar (x d)) := by
      rw [bar_bar]
      exact fun h3 => hd h3.symm
    rw [step, h1, push_zero h2]
    rfl
  | succ n hn ih =>
    intro k hk
    have hn' : d < n := hn
    have h1 : ((pre x n)⁻¹ • y : Boundary) 0 ≠ bar (bar (x n)) := by
      rw [ih 0 (by omega), bar_bar]
      intro h2
      have h3 := x.reduced (n - 1)
      rw [show n - 1 + 1 = n by omega] at h3
      exact h3 h2.symm
    rw [step]
    cases k with
    | zero => exact push_zero h1
    | succ k =>
      rw [push_succ h1, ih k (by omega)]
      exact congrArg (fun i => bar (x i)) (by omega)

/-- **Equal tails give a group element** that replaces one finite prefix by the other. -/
theorem smul_of_tails {x y : Boundary} {c d : ℕ} (h : ∀ k, y (d + k) = x (c + k)) :
    (pre y d * (pre x c)⁻¹) • x = y := by
  have h1 : (pre x c)⁻¹ • x = drop d y := by
    rw [inv_smul_eq_iff]
    have h2 : drop d y = drop c x := ext h
    rw [h2, pre_smul_drop]
  rw [mul_smul, h1, pre_smul_drop]

/-! ### Dense orbits -/

/-- Every orbit meets every prefix cylinder. -/
theorem exists_smul_prefix (x y : Boundary) (n : ℕ) :
    ∃ g : FreeGroup Bool, ∀ k < n, (g • x) k = y k := by
  cases n with
  | zero => exact ⟨1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n =>
    obtain ⟨m, h1, h2⟩ := exists_letter (x 0) (y n)
    let z : Boundary := push m x
    have hz : z 0 = m := push_zero h1
    -- the prefix, the connecting letter and `x`
    let u : Boundary := ⟨fun k => if k < n + 1 then y k else z (k - (n + 1)), by
      intro k
      by_cases h3 : k + 1 < n + 1
      · simp only [if_pos h3, if_pos (Nat.lt_of_succ_lt h3)]
        exact y.reduced k
      · by_cases h4 : k < n + 1
        · obtain rfl : k = n := by omega
          simp only [if_neg h3, if_pos h4, Nat.sub_self, hz]
          exact h2
        · simp only [if_neg h3, if_neg h4]
          rw [show k + 1 - (n + 1) = k - (n + 1) + 1 by omega]
          exact z.reduced _⟩
    have hu : ∀ k, u (n + 1 + k) = z (0 + k) := by
      intro k
      change (if n + 1 + k < n + 1 then y (n + 1 + k) else z (n + 1 + k - (n + 1))) = _
      rw [if_neg (by omega)]
      exact congrArg z (by omega)
    refine ⟨pre u (n + 1) * (pre z 0)⁻¹ * FreeGroup.mk [m], fun k hk => ?_⟩
    rw [mul_smul, smul_letter, smul_of_tails hu]
    exact if_pos hk

/-- **Every orbit is dense in the boundary.** -/
theorem dense_orbit (x : Boundary) : Dense (MulAction.orbit (FreeGroup Bool) x) := by
  refine dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ => ?_
  obtain ⟨n, hn⟩ := exists_prefix_subset hU hy
  obtain ⟨g, hg⟩ := exists_smul_prefix x y n
  exact ⟨g • x, hn _ hg, ⟨g, rfl⟩⟩

end Boundary

end Paper1
