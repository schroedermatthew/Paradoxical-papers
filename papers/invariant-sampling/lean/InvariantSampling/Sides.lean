import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! Section 5. Split each nonsingleton class at its first nonconstant bit. -/

open MeasurableSpace Set
namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- The enumeration supplied by [K, Theorem 3.4]. Repetitions are allowed. -/
structure Enumeration (E : Setoid X) where
  T : ℕ → X → X
  meas : ∀ i, Measurable (T i)
  covers : ∀ x y, E.r x y ↔ ∃ i, T i x = y

def Moves (E : Setoid X) (x : X) : Prop := ∃ y, E.r x y ∧ y ≠ x

omit [MeasurableSpace X] in
lemma moves_iff {x y : X} (h : E.r x y) : Moves E x ↔ Moves E y := by
  by_cases e : x = y
  · rw [e]
  exact ⟨fun _ => ⟨x, E.symm h, e⟩, fun _ => ⟨y, h, Ne.symm e⟩⟩

theorem Enumeration.measurable_moves [MeasurableEq X] (a : Enumeration E) :
    MeasurableSet {x | Moves E x} := by
  have he : {x | Moves E x} = ⋃ i, {x | a.T i x ≠ x} := by
    ext x
    simp only [mem_ofPred_eq, Moves, a.covers, mem_iUnion]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, h⟩
      exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, ⟨i, rfl⟩, h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (measurableSet_eq_fun (a.meas i) measurable_id).compl

structure Split (E : Setoid X) where
  side : X → Bool
  measurable : Measurable side
  pick : Bool → X → X
  measPick : ∀ b, Measurable (pick b)
  related : ∀ b x, E.r x (pick b x)
  hits : ∀ b x, Moves E x → side (pick b x) = b

/-- An invariant search for a bit, followed by two searches in the enumeration. -/
theorem split_exists [StandardBorelSpace X] (a : Enumeration E) :
    Nonempty (Split E) := by
  classical
  let f (n : ℕ) (x : X) := mapNatBool X x n
  have mf (n : ℕ) : Measurable (f n) :=
    (measurable_pi_apply n).comp (measurable_mapNatBool X)
  let P (n : ℕ) (x : X) := ¬ Moves E x ∨ ∀ b : Bool, ∃ y, E.r x y ∧ f n y = b
  have hp (x : X) : ∃ n, P n x := by
    by_cases hx : Moves E x
    · obtain ⟨y, hr, hne⟩ := hx
      have hd : ∃ n, f n y ≠ f n x := by
        by_contra! h
        exact hne (injective_mapNatBool X (funext h))
      obtain ⟨n, hn⟩ := hd
      refine ⟨n, Or.inr fun b => ?_⟩
      by_cases e : f n x = b
      · exact ⟨x, E.refl x, e⟩
      exact ⟨y, hr, by cases b <;> cases e₁ : f n x <;> cases e₂ : f n y <;>
        simp_all only [ne_eq, not_true_eq_false, Bool.true_eq_false, Bool.false_eq_true]⟩
    exact ⟨0, Or.inl hx⟩
  have mp (n : ℕ) : MeasurableSet {x | P n x} := by
    suffices h : MeasurableSet {x | ∀ b : Bool, ∃ y, E.r x y ∧ f n y = b} from
      a.measurable_moves.compl.union h
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun b => ?_
    have he : {x | ∃ y, E.r x y ∧ f n y = b} = ⋃ i, {x | f n (a.T i x) = b} := by
      ext x
      simp only [mem_ofPred_eq, a.covers, mem_iUnion]
      constructor
      · rintro ⟨y, ⟨i, rfl⟩, h⟩
        exact ⟨i, h⟩
      · rintro ⟨i, h⟩
        exact ⟨_, ⟨i, rfl⟩, h⟩
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_eq_fun ((mf n).comp (a.meas i)) measurable_const
  let side (x : X) := f (Nat.find (hp x)) x
  have ms : Measurable side := Measurable.find mf mp hp
  have inv {x y : X} (hr : E.r x y) : Nat.find (hp x) = Nat.find (hp y) := by
    have eq (n : ℕ) : P n x ↔ P n y := by
      have h (z : X) : E.r x z ↔ E.r y z :=
        ⟨E.trans (E.symm hr), E.trans hr⟩
      simp only [P, moves_iff hr, h]
    exact le_antisymm (Nat.find_min' (hp x) ((eq _).mpr (Nat.find_spec (hp y))))
      (Nat.find_min' (hp y) ((eq _).mp (Nat.find_spec (hp x))))
  let Q (b : Bool) (i : ℕ) (x : X) := ¬ Moves E x ∨ side (a.T i x) = b
  have hq (b : Bool) (x : X) : ∃ i, Q b i x := by
    by_cases hx : Moves E x
    · obtain ⟨y, hr, hy⟩ := (Nat.find_spec (hp x)).resolve_left (not_not.mpr hx) b
      obtain ⟨i, hi⟩ := (a.covers x y).mp hr
      exact ⟨i, Or.inr (by rw [hi]; unfold side; rw [← inv hr]; exact hy)⟩
    exact ⟨0, Or.inl hx⟩
  exact ⟨side, ms, fun b x => a.T (Nat.find (hq b x)) x,
    fun b => Measurable.find a.meas (fun i => a.measurable_moves.compl.union
      (measurableSet_eq_fun (ms.comp (a.meas i)) measurable_const)) (hq b),
    fun b x => (a.covers _ _).mpr ⟨_, rfl⟩,
    fun b x hx => (Nat.find_spec (hq b x)).resolve_left (not_not.mpr hx)⟩

end InvariantSampling
