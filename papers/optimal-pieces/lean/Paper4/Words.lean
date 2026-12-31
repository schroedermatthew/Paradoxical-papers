import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.SuccPred
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Paper 4: finite and infinite reduced words (Section 13.4)

A word is a function `ℕ → Option Letter`. The value `none` means that the word has ended. With the product
topology every finite word is isolated, and the infinite words with the same first `N` letters have the same
neighborhoods as in the text. A letter `(i, true)` is the generator `i`, and `(i, false)` is its inverse.
-/

namespace Paper4

open Topology TopologicalSpace

variable {κ : Type*}

/-- The inverse letter. -/
def bar (l : κ × Bool) : κ × Bool := (l.1, !l.2)

@[simp] theorem bar_bar (l : κ × Bool) : bar (bar l) = l := by
  obtain ⟨i, b⟩ := l
  simp [bar]

theorem bar_ne (l : κ × Bool) : bar l ≠ l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [bar]

theorem bar_injective : Function.Injective (bar : κ × Bool → κ × Bool) := fun l l' h => by
  rw [← bar_bar l, h, bar_bar]

theorem mk_bar (l : κ × Bool) : FreeGroup.mk [bar l] = (FreeGroup.mk [l])⁻¹ := rfl

/-- **Finite and infinite reduced words.** After its end a word stays at `none`, and no letter is followed
by its inverse. -/
def Word (κ : Type*) : Type _ :=
  {w : ℕ → Option (κ × Bool) // ∀ n, (w n = none → w (n + 1) = none) ∧
    ∀ l, w n = some l → w (n + 1) ≠ some (bar l)}

namespace Word

instance : CoeFun (Word κ) fun _ => ℕ → Option (κ × Bool) := ⟨Subtype.val⟩

theorem ext {w w' : Word κ} (h : ∀ n, w n = w' n) : w = w' := Subtype.ext (funext h)

theorem ended (w : Word κ) {n : ℕ} (h : w n = none) : w (n + 1) = none := (w.2 n).1 h

theorem reduced (w : Word κ) {n : ℕ} {l : κ × Bool} (h : w n = some l) : w (n + 1) ≠ some (bar l) :=
  (w.2 n).2 l h

/-- The letters carry the discrete topology. -/
local instance letterTopology : TopologicalSpace (Option (κ × Bool)) := ⊥

local instance letterDiscrete : DiscreteTopology (Option (κ × Bool)) := ⟨rfl⟩

instance : TopologicalSpace (Word κ) := instTopologicalSpaceSubtype

theorem isOpen_letter (n : ℕ) (a : Option (κ × Bool)) : IsOpen {w : Word κ | w n = a} := by
  have h : Continuous fun w : Word κ => w n :=
    (continuous_apply (A := fun _ : ℕ => Option (κ × Bool)) n).comp continuous_subtype_val
  exact (isOpen_discrete ({a} : Set (Option (κ × Bool)))).preimage h

theorem isClopen_letter (n : ℕ) (a : Option (κ × Bool)) : IsClopen {w : Word κ | w n = a} := by
  refine ⟨?_, isOpen_letter n a⟩
  have h : {w : Word κ | w n = a}ᶜ =
      ⋃ b : {b : Option (κ × Bool) // b ≠ a}, {w : Word κ | w n = (b : Option (κ × Bool))} := by
    ext w
    simp
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion fun b => isOpen_letter n _

/-- A map into the words is continuous if each letter is locally constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Word κ} :
    Continuous f ↔ ∀ n a, IsOpen {x | f x n = a} := by
  refine ⟨fun h n a => (isOpen_letter n a).preimage h, fun h => ?_⟩
  refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
  exact continuous_discrete_rng.2 fun a => h n a

/-- **The topology of the text**: a neighborhood of `w` contains all words with the same first `N` letters,
for some `N`. For a finite word this is the word alone if `N` is greater than its length. -/
theorem exists_prefix_subset {U : Set (Word κ)} (hU : IsOpen U) {w : Word κ} (hw : w ∈ U) :
    ∃ N, ∀ w' : Word κ, (∀ n < N, w' n = w n) → w' ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hV w.1 hw
  refine ⟨I.sup id + 1, fun w' h => hsub fun n hn => ?_⟩
  rw [h n (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))]
  exact (hu n hn).2

instance : T2Space (Word κ) := by
  refine ⟨fun w w' h => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, w n ≠ w' n := by
    by_contra h1
    push Not at h1
    exact h (ext h1)
  refine ⟨_, _, isOpen_letter n (w n), isOpen_letter n (w' n), rfl, rfl, ?_⟩
  rw [Set.disjoint_left]
  rintro v h1 h2
  exact hn (h1.symm.trans h2)

/-! ### Prepending and canceling a letter -/

/-- The empty word. -/
def empty : Word κ := ⟨fun _ => none, fun _ => ⟨fun _ => rfl, fun _ h => absurd h (by simp)⟩⟩

/-- The word without its first letter. -/
def tail (w : Word κ) : Word κ := ⟨fun n => w (n + 1), fun n => w.2 (n + 1)⟩

/-- Prepend a letter that does not cancel. -/
def cons (l : κ × Bool) (w : Word κ) (h : w 0 ≠ some (bar l)) : Word κ :=
  ⟨fun n => Nat.casesOn n (some l) fun n => w n, fun n => by
    cases n with
    | zero => exact ⟨fun h1 => absurd h1 (by simp), fun l' h1 => by
        have h2 : l = l' := Option.some.inj h1
        subst h2
        exact h⟩
    | succ n => exact w.2 n⟩

@[simp] theorem cons_zero (l : κ × Bool) (w : Word κ) (h) : cons l w h 0 = some l := rfl
@[simp] theorem cons_succ (l : κ × Bool) (w : Word κ) (h) (n : ℕ) : cons l w h (n + 1) = w n := rfl
@[simp] theorem tail_apply (w : Word κ) (n : ℕ) : tail w n = w (n + 1) := rfl

open Classical in
/-- Multiply by a letter from the left: prepend it, or cancel the first letter if that is its inverse. -/
noncomputable def push (l : κ × Bool) (w : Word κ) : Word κ := if h : w 0 = some (bar l) then tail w else cons l w h

theorem push_of_eq {l : κ × Bool} {w : Word κ} (h : w 0 = some (bar l)) : push l w = tail w := dif_pos h

theorem push_of_ne {l : κ × Bool} {w : Word κ} (h : w 0 ≠ some (bar l)) : push l w = cons l w h := dif_neg h

theorem push_bar_push (l : κ × Bool) (w : Word κ) : push (bar l) (push l w) = w := by
  by_cases h : w 0 = some (bar l)
  · rw [push_of_eq h]
    have h1 : tail w 0 ≠ some (bar (bar l)) := w.reduced h
    rw [push_of_ne h1]
    refine ext fun n => ?_
    cases n with
    | zero => exact h.symm
    | succ n => rfl
  · rw [push_of_ne h]
    have h1 : cons l w h 0 = some (bar (bar l)) := by rw [bar_bar]; rfl
    rw [push_of_eq h1]
    exact ext fun n => rfl

theorem push_push_bar (l : κ × Bool) (w : Word κ) : push l (push (bar l) w) = w := by
  have h := push_bar_push (bar l) w
  rwa [bar_bar] at h

theorem continuous_push (l : κ × Bool) : Continuous (push l) := by
  rw [continuous_iff]
  intro n a
  have h1 := isClopen_letter (κ := κ) 0 (some (bar l))
  have h2 : {w : Word κ | push l w n = a} =
      ({w | w 0 = some (bar l)} ∩ {w | w (n + 1) = a}) ∪
        ({w | w 0 = some (bar l)}ᶜ ∩ {w | (Nat.casesOn n (some l) fun n => w n : Option (κ × Bool)) = a}) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases h : w 0 = some (bar l)
    · rw [push_of_eq h]
      simp [h]
    · rw [push_of_ne h]
      simp only [h, not_false_eq_true, true_and, false_and, false_or]
      rfl
  rw [h2]
  refine (h1.2.inter (isOpen_letter _ _)).union (h1.compl.2.inter ?_)
  cases n with
  | zero =>
    change IsOpen {w : Word κ | (some l : Option (κ × Bool)) = a}
    exact isOpen_const
  | succ n => exact isOpen_letter n a

/-- The homeomorphism of a generator. -/
noncomputable def letterHomeo (i : κ) : Word κ ≃ₜ Word κ where
  toFun := push (i, true)
  invFun := push (i, false)
  left_inv := push_bar_push (i, true)
  right_inv := push_push_bar (i, true)
  continuous_toFun := continuous_push _
  continuous_invFun := continuous_push _

/-- The action as a homomorphism. -/
noncomputable def actHom : FreeGroup κ →* (Word κ ≃ₜ Word κ) := FreeGroup.lift letterHomeo

/-- **The free group acts on the words** by multiplication from the left, followed by cancellation. -/
noncomputable instance : MulAction (FreeGroup κ) (Word κ) where
  smul g w := actHom g w
  one_smul w := by
    change actHom 1 w = w
    rw [map_one]
    rfl
  mul_smul g h w := by
    change actHom (g * h) w = actHom g (actHom h w)
    rw [_root_.map_mul]
    rfl

instance : ContinuousConstSMul (FreeGroup κ) (Word κ) := ⟨fun g => (actHom g).continuous⟩

theorem smul_letter (l : κ × Bool) (w : Word κ) : FreeGroup.mk [l] • w = push l w := by
  obtain ⟨i, b⟩ := l
  cases b
  · change actHom (FreeGroup.mk [bar (i, true)]) w = _
    rw [mk_bar, map_inv]
    change (actHom (FreeGroup.of i))⁻¹ w = _
    rw [actHom, FreeGroup.lift_apply_of]
    rfl
  · change actHom (FreeGroup.of i) w = _
    rw [actHom, FreeGroup.lift_apply_of]
    rfl

/-- A map that commutes with all letters commutes with the group. -/
theorem smul_eq_of_letters {X Y : Type*} [MulAction (FreeGroup κ) X] [MulAction (FreeGroup κ) Y] {f : X → Y}
    (h : ∀ (l : κ × Bool) x, f (FreeGroup.mk [l] • x) = FreeGroup.mk [l] • f x) (g : FreeGroup κ) (x : X) :
    f (g • x) = g • f x := by
  induction g using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => exact h (i, true) x
  | inv_of i _ => exact h (i, false) x
  | mul g g' hg hg' => rw [mul_smul, mul_smul, hg, hg']

/-- The finite word of a group element is its reduced word: `g • empty` has the letters of `g.toWord`. -/
theorem smul_empty_apply [DecidableEq κ] (g : FreeGroup κ) (n : ℕ) :
    (g • (empty : Word κ)) n = g.toWord[n]? := by
  have key : ∀ (L : List (κ × Bool)) (n : ℕ),
      (FreeGroup.mk L • (empty : Word κ)) n = (FreeGroup.mk L).toWord[n]? := by
    intro L
    induction L with
    | nil =>
      intro n
      rw [← FreeGroup.one_eq_mk, one_smul, FreeGroup.toWord_one]
      rfl
    | cons l L ih =>
      intro n
      have h1 : FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L := by simp
      rw [h1, mul_smul, smul_letter]
      have h2 : (FreeGroup.mk [l] * FreeGroup.mk L).toWord =
          (match (FreeGroup.mk L).toWord with
            | [] => [l]
            | hd :: tl => if l.1 = hd.1 ∧ l.2 = !hd.2 then tl else l :: hd :: tl) := by
        rw [← h1, FreeGroup.toWord_mk, FreeGroup.reduce.cons, ← FreeGroup.toWord_mk]
        cases (FreeGroup.mk L).toWord <;> rfl
      rw [h2]
      have h0 := ih 0
      rcases h3 : (FreeGroup.mk L).toWord with _ | ⟨hd, tl⟩
      · rw [h3] at h0
        have h4 : (FreeGroup.mk L • (empty : Word κ)) 0 ≠ some (bar l) := by rw [h0]; simp
        rw [push_of_ne h4]
        cases n with
        | zero => simp
        | succ n => simp [ih n, h3]
      · rw [h3] at h0
        by_cases h5 : l.1 = hd.1 ∧ l.2 = !hd.2
        · have h6 : hd = bar l := by
            obtain ⟨i, b⟩ := l
            obtain ⟨i', b'⟩ := hd
            simp only at h5
            simp [bar, h5.1, h5.2]
          have h4 : (FreeGroup.mk L • (empty : Word κ)) 0 = some (bar l) := by rw [h0, h6]; simp
          simp only [h5, and_self, if_true]
          rw [push_of_eq h4, tail_apply, ih, h3]
          simp
        · have h4 : (FreeGroup.mk L • (empty : Word κ)) 0 ≠ some (bar l) := by
            rw [h0]
            intro h6
            have h7 : hd = bar l := by simpa using h6
            exact h5 (by rw [h7]; simp [bar])
          simp only [h5, if_false]
          rw [push_of_ne h4]
          cases n with
          | zero => simp
          | succ n => simp [ih n, h3]
  have h := key g.toWord n
  rwa [FreeGroup.mk_toWord] at h

/-- Every finite word is the reduced word of a group element. -/
theorem exists_smul_empty {n : ℕ} : ∀ {w : Word κ}, w n = none → ∃ g : FreeGroup κ, g • (empty : Word κ) = w := by
  induction n with
  | zero =>
    intro w h
    refine ⟨1, ext fun k => ?_⟩
    rw [one_smul]
    induction k with
    | zero => exact h.symm
    | succ k ih => exact (w.ended ih.symm).symm
  | succ n ih =>
    intro w h
    rcases h0 : w 0 with _ | l
    · refine ⟨1, ext fun k => ?_⟩
      rw [one_smul]
      induction k with
      | zero => exact h0.symm
      | succ k ih => exact (w.ended ih.symm).symm
    · obtain ⟨g, hg⟩ := ih (w := tail w) h
      refine ⟨FreeGroup.mk [l] * g, ?_⟩
      rw [mul_smul, hg, smul_letter, ← bar_bar l, ← push_of_eq (l := bar l) (by rw [bar_bar]; exact h0)]
      exact push_bar_push (bar l) w

/-! ### Infinite words -/

/-- The word never ends. -/
def IsInfinite (w : Word κ) : Prop := ∀ n, w n ≠ none

theorem IsInfinite.push {w : Word κ} (h : w.IsInfinite) (l : κ × Bool) : (push l w).IsInfinite := by
  intro n
  by_cases h1 : w 0 = some (bar l)
  · rw [push_of_eq h1]
    exact h (n + 1)
  · rw [push_of_ne h1]
    cases n with
    | zero => simp
    | succ n => exact h n

theorem IsInfinite.smul {w : Word κ} (h : w.IsInfinite) (g : FreeGroup κ) : (g • w).IsInfinite := by
  induction g using FreeGroup.induction_on generalizing w with
  | one => simpa using h
  | of i =>
    have h1 := h.push (i, true)
    rwa [← smul_letter] at h1
  | inv_of i _ =>
    have h1 := h.push (i, false)
    rwa [← smul_letter] at h1
  | mul g g' hg hg' =>
    rw [mul_smul]
    exact hg (hg' h)

end Word

/-- **The boundary of the free group**, as an invariant set of words: the infinite reduced words. -/
def ends (κ : Type*) : SubMulAction (FreeGroup κ) (Word κ) where
  carrier := {w | w.IsInfinite}
  smul_mem' g _ h := h.smul g

end Paper4
