import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Section 4. Removing dependence on the past

Coordinate `n` in Lean is coordinate `n + 1` in the paper. The past at that
coordinate therefore has length `n`. The tree for a prescribed prefix has
one available digit within that prefix and all digits up to the threshold
afterwards. Its level maxima are measurable in the base point.
-/

open Filter

namespace OccasionalBounds

namespace Waiting

abbrev Prefix := Σ n : ℕ, Fin n → ℕ

/-- Extend a node by the prescribed digit, or after the prefix by any digit at most `k`. -/
def extensions (p : Prefix) {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :
    Finset (Fin (n + 1) → ℕ) :=
  (if hn : n < p.1 then {p.2 ⟨n, hn⟩} else Finset.range (k + 1)).image
    (fun a => Fin.snoc (α := fun _ => ℕ) s a)

/-- The length-`n` nodes, built one digit at a time. -/
def level (h : Prefix → ℕ) (p : Prefix) : (n : ℕ) → Finset (Fin n → ℕ)
  | 0 => {Fin.elim0}
  | n + 1 => (level h p n).biUnion fun s => extensions p s (h ⟨n, s⟩)

/-- Each level has a node, even if all thresholds vanish. -/
theorem level_nonempty (h : Prefix → ℕ) (p : Prefix) (n : ℕ) :
    (level h p n).Nonempty := by
  induction n with
  | zero => exact Finset.singleton_nonempty _
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    have he : (extensions p s (h ⟨n, s⟩)).Nonempty := by
      apply Finset.Nonempty.image
      split
      · exact Finset.singleton_nonempty _
      · exact Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
    obtain ⟨t, ht⟩ := he
    exact ⟨t, Finset.mem_biUnion.mpr ⟨s, hs, ht⟩⟩

variable {X : Type} [MeasurableSpace X] {h : X → Prefix → ℕ}

/-- Membership in each finite level is a countable disjunction over predecessor nodes. -/
theorem measurable_level (hm : ∀ s, Measurable fun x => h x s) (p : Prefix) (n : ℕ) :
    Measurable fun x => level (h x) p n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine measurable_finset_iff.mpr fun t => ?_
    simp only [level, Finset.mem_biUnion]
    refine Measurable.exists fun s => (measurable_finset_iff.mp ih s).and ?_
    exact (measurable_of_countable fun k => t ∈ extensions p s k).comp (hm ⟨n, s⟩)

/-- The largest possible digit at coordinate `n` in this tree, denoted by `aᵢ(x,n)`. -/
def digitMax (g : Prefix → ℕ) (p : Prefix) (n : ℕ) : ℕ :=
  (level g p (n + 1)).sup fun s => s (Fin.last n)

theorem digitMax_attained (g : Prefix → ℕ) (p : Prefix) (n : ℕ) :
    ∃ s ∈ level g p (n + 1), s (Fin.last n) = digitMax g p n :=
  Finset.sup_mem_of_nonempty (f := fun s : Fin (n + 1) → ℕ => s (Fin.last n))
    (level_nonempty g p (n + 1))

theorem measurable_digitMax (hm : ∀ s, Measurable fun x => h x s) (p : Prefix) (n : ℕ) :
    Measurable fun x => digitMax (h x) p n :=
  (measurable_of_countable fun T : Finset (Fin (n + 1) → ℕ) =>
    T.sup fun s => s (Fin.last n)).comp (measurable_level hm p (n + 1))

/-- A sequence obeying the thresholds from `m` onwards stays in the tree
prescribing precisely its first `m` coordinates. -/
theorem branch (g : Prefix → ℕ) (v : ℕ → ℕ) (m : ℕ)
    (hv : ∀ n ≥ m, v n ≤ g ⟨n, fun i => v i.val⟩) (n : ℕ) :
    (fun i : Fin n => v i.val) ∈ level g ⟨m, fun i => v i.val⟩ n := by
  induction n with
  | zero =>
    apply Finset.mem_singleton.mpr
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    refine Finset.mem_biUnion.mpr ⟨_, ih, Finset.mem_image.mpr ⟨v n, ?_, ?_⟩⟩
    · split
      · exact Finset.mem_singleton.mpr rfl
      · next hn => exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hv n (le_of_not_gt hn)))
    · exact Fin.snoc_init_self (fun i : Fin (n + 1) => v i.val)

/-- The diagonal maximum over the first `n + 1` trees. -/
def diagonal (e : ℕ → Prefix) (g : Prefix → ℕ) (n : ℕ) : ℕ :=
  Finset.univ.sup fun i : Fin (n + 1) => digitMax g (e i.val) n

theorem measurable_diagonal (hm : ∀ s, Measurable fun x => h x s) (e : ℕ → Prefix) :
    Measurable fun x => diagonal e (h x) := by
  refine Measurable.of_eval fun n => ?_
  have ha : Measurable fun x (i : Fin (n + 1)) => digitMax (h x) (e i.val) n :=
    Measurable.of_eval fun i => measurable_digitMax hm (e i.val) n
  exact (measurable_of_countable fun a : Fin (n + 1) → ℕ => Finset.univ.sup a).comp ha

theorem le_diagonal (e : ℕ → Prefix) (g : Prefix → ℕ) (i n : ℕ) (hi : i ≤ n) :
    digitMax g (e i) n ≤ diagonal e g n := by
  let k : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  let a (j : Fin (n + 1)) := digitMax g (e j.val) n
  change a k ≤ Finset.univ.sup a
  exact Finset.le_sup (s := Finset.univ) (f := a) (b := k) (Finset.mem_univ k)

theorem branch_le (g : Prefix → ℕ) (v : ℕ → ℕ) (m : ℕ)
    (hv : ∀ n ≥ m, v n ≤ g ⟨n, fun i => v i.val⟩) (n : ℕ) :
    v n ≤ digitMax g ⟨m, fun i => v i.val⟩ n :=
  Finset.le_sup (f := fun s : Fin (n + 1) → ℕ => s (Fin.last n))
    (branch g v m hv (n + 1))

end Waiting

open Waiting

/-- Lemma 2. One measurable bound works for all sequences. Exceeding it
infinitely often forces infinitely many strict successes at the actual past. -/
theorem lemma2 {X : Type} [MeasurableSpace X] (h : X → (Σ n : ℕ, Fin n → ℕ) → ℕ)
    (hm : ∀ s, Measurable fun x => h x s) :
    ∃ L : X → ℕ → ℕ, Measurable L ∧ ∀ x (v : ℕ → ℕ),
      (¬ ∀ᶠ n in atTop, v n ≤ L x n) →
      ∃ᶠ n in atTop, h x ⟨n, fun i => v i.val⟩ < v n := by
  obtain ⟨e, he⟩ := exists_surjective_nat Prefix
  refine ⟨fun x => diagonal e (h x), measurable_diagonal hm e, ?_⟩
  intro x v hexceed
  by_contra hfail
  obtain ⟨m, hm⟩ := eventually_atTop.mp (not_frequently.mp hfail)
  obtain ⟨i, hi⟩ := he ⟨m, fun j => v j.val⟩
  apply hexceed
  refine eventually_atTop.mpr ⟨i, fun n hn => ?_⟩
  apply le_trans _ (le_diagonal e (h x) i n hn)
  rw [hi]
  exact branch_le (h x) v m (fun k hk => le_of_not_gt (hm k hk)) n

end OccasionalBounds
