import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! §§1.1 and 3.4. Increasing finite Borel relations and clipping by class size. -/

namespace FiniteDeadlines

open MulAction
open scoped Classical
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- The cell of the partition containing the indicated point. -/
def cell (R : Setoid X) (x : X) : Set X := {y | R x y}

omit [MeasurableSpace X] in
theorem cell_eq {R : Setoid X} {x y : X} (h : R x y) : cell R x = cell R y := by
  ext z
  exact ⟨R.trans (R.symm h), R.trans h⟩

/-- A sequence of increasing finite-class Borel subrelations of orbit equivalence. -/
structure Tower (G : Type*) [Group G] [MulAction G X] (F : ℕ → Setoid X) : Prop where
  test : ∀ n, Measurable fun p : X × X => F n p.1 p.2
  finite : ∀ n x, (cell (F n) x).Finite
  inc : ∀ {i j}, i ≤ j → ∀ {x y}, F i x y → F j x y
  inside : ∀ {i x y}, F i x y → orbitRel G X x y

def Exhausts (G : Type*) [Group G] [MulAction G X] (F : ℕ → Setoid X) : Prop :=
  ∀ ⦃x y⦄, orbitRel G X x y → ∃ i, F i x y

/-- §1.2. The inclusions in the union equality are in Tower.inside and Exhausts. -/
def Hyperfinite (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ F : ℕ → Setoid X, Tower G F ∧ Exhausts G F

variable {F : ℕ → Setoid X} [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- Counting distinct translates tests the class size even when the action has stabilizers. -/
theorem Tower.small (h : Tower G F) (j m : ℕ) :
    Measurable fun x => (cell (F j) x).ncard ≤ m := by
  have eq : (fun x => (cell (F j) x).ncard ≤ m) =
      fun x => ¬ ∃ a : Fin (m+1) → G, (∀ i, F j x (a i • x)) ∧
        ∀ i k, a i • x = a k • x → i = k := by
    funext x
    apply propext
    rw [← not_lt, Nat.lt_iff_add_one_le, ← ENat.natCast_le_natCast, (h.finite j x).cast_ncard_eq,
      Set.le_encard_iff_exists_fin_injective]
    apply not_congr
    constructor
    · rintro ⟨f, hf, hi⟩
      have reach (i) : ∃ a : G, a • x = f i :=
        (orbitRel G X).symm (h.inside (i := j) (x := x) (y := f i) (hf i))
      choose a ha using reach
      exact ⟨a, fun i => (ha i).symm ▸ (show F j x (f i) from hf i),
        fun i k e => hi ((ha i).symm.trans (e.trans (ha k)))⟩
    · rintro ⟨a, ha, hi⟩
      exact ⟨fun i => a i • x, ha, fun {i k} => hi i k⟩
  rw [eq]
  refine Measurable.not (Measurable.exists fun a => Measurable.and ?_ ?_)
  · exact Measurable.forall fun i =>
      (h.test j).comp (measurable_id.prodMk (measurable_const_smul (a i)))
  · exact Measurable.forall fun i => Measurable.forall fun k =>
      ((measurable_const_smul (a i)).eq (measurable_const_smul (a k))).imp measurable_const

/-- Equality is stage zero. At printed stage n+1 take the largest eligible class.
Writing out the union of the nested candidates avoids making a separate choice. -/
def eligible (F : ℕ → Setoid X) (n : ℕ) (x y : X) : Prop :=
  x = y ∨ ∃ j ≤ n, (cell (F j) x).ncard ≤ n+1 ∧ F j x y

omit [MeasurableSpace X] [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X] in
private theorem eligible_symm {n} {x y : X} (e : eligible F n x y) : eligible F n y x := by
  rcases e with rfl | ⟨j, hj, hs, r⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, hj, cell_eq r ▸ hs, (F j).symm r⟩

omit [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X] in
/-- The union above really is the class at the last eligible index, or equality. -/
theorem Tower.lastClass (h : Tower G F) (n : ℕ) (x : X) :
    {y | eligible F n x y} = {x} ∨
    ∃ j ≤ n, (cell (F j) x).ncard ≤ n+1 ∧ {y | eligible F n x y} = cell (F j) x := by
  let p (i : ℕ) := (cell (F i) x).ncard ≤ n+1
  by_cases he : ∃ i ≤ n, p i
  · obtain ⟨i, hi, hp⟩ := he
    let j := Nat.findGreatest p n
    have hj : j ≤ n := Nat.findGreatest_le _
    have hs : p j := Nat.findGreatest_spec hi hp
    right
    refine ⟨j, hj, hs, ?_⟩
    ext y
    constructor
    · rintro (rfl | ⟨k, hk, sk, r⟩)
      · exact (F j).refl _
      · exact h.inc (show k ≤ j from Nat.le_findGreatest hk sk) r
    · exact fun r => Or.inr ⟨j, hj, hs, r⟩
  · left
    ext y
    constructor
    · rintro (rfl | ⟨j, hj, hs, _⟩)
      · exact rfl
      · exact (he ⟨j, hj, hs⟩).elim
    · exact fun e => Or.inl (Eq.symm e)

def Tower.clip (h : Tower G F) (n : ℕ) : Setoid X where
  r := eligible F n
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, eligible_symm, ?_⟩
    intro x y z xy yz
    have yx := eligible_symm xy
    rcases yx with rfl | ⟨i, hi, si, rx⟩
    · exact yz
    rcases yz with rfl | ⟨j, hj, sj, rz⟩
    · exact xy
    rcases le_total i j with le | le
    · have r := (F j).symm (h.inc le rx)
      exact Or.inr ⟨j, hj, (cell_eq r).symm ▸ sj, (F j).trans r rz⟩
    · have r := (F i).symm rx
      exact Or.inr ⟨i, hi, (cell_eq r).symm ▸ si, (F i).trans r (h.inc le rz)⟩

/-- Clipping also works for a tower exhausting only a subrelation. -/
theorem Tower.clipped (hr : Tower G F) :
    Tower G hr.clip ∧ ∀ n x, (cell (hr.clip n) x).ncard ≤ n+1 := by
  have bound (n x) : (cell (hr.clip n) x).Finite ∧ (cell (hr.clip n) x).ncard ≤ n+1 := by
    change {y | eligible F n x y}.Finite ∧ {y | eligible F n x y}.ncard ≤ n+1
    rcases hr.lastClass n x with e | ⟨j, _, hs, e⟩
    · rw [e]
      exact ⟨Set.finite_singleton _, by simp⟩
    · rw [e]
      exact ⟨hr.finite j x, hs⟩
  refine ⟨⟨?_, fun n x => (bound n x).1, ?_, ?_⟩, fun n x => (bound n x).2⟩
  · intro n
    change Measurable fun p : X × X => eligible F n p.1 p.2
    unfold eligible
    exact (measurable_fst.eq measurable_snd).or (Measurable.exists fun j =>
      measurable_const.and (((hr.small j (n+1)).comp measurable_fst).and (hr.test j)))
  · intro i j le x y e
    rcases e with rfl | ⟨k, hk, hs, r⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk.trans le, hs.trans (Nat.succ_le_succ le), r⟩
  · intro i x y e
    rcases e with rfl | ⟨k, _, _, r⟩
    · exact (orbitRel G X).refl _
    · exact hr.inside r

/-- §3.4. Every hyperfinite orbit relation admits an admissible increasing exhaustion. -/
theorem bounded_exhaustion (hf : Hyperfinite G X) :
    ∃ P : ℕ → Setoid X, Tower G P ∧ Exhausts G P ∧
      ∀ n x, (cell (P n) x).ncard ≤ n+1 := by
  obtain ⟨R, hr, hex⟩ := hf
  refine ⟨hr.clip,hr.clipped.1,?_,hr.clipped.2⟩
  intro x y e
  obtain ⟨j, r⟩ := hex e
  exact ⟨max j (cell (R j) x).ncard, Or.inr
    ⟨j, le_max_left _ _, Nat.le_succ_of_le (le_max_right _ _), r⟩⟩

end
end FiniteDeadlines
