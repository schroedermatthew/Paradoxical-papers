import Paper7.ShortData

/-! # Paper 7, §15. One round of local path accounting

For each path label, carry its mass forward along the prescribed
involution. A padding symbol and a generator that fixes the current
vertex both contribute to the stationary mass. Only actual moves
are counted as departures and arrivals.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
namespace Paper7.TreeGame.Short

variable {n : ℕ} {A : Type}

def go : Option (Palette n) → X n → X n
  | none => id
  | some i => turn i

theorem go_cont (c : Option (Palette n)) : Continuous (go c) := by
  cases c with
  | none => exact continuous_id
  | some i => exact continuous_turn i

theorem go_twice (c : Option (Palette n)) : Involutive (go c) := by
  cases c with
  | none => exact fun _ => rfl
  | some i => exact invol i

def push (k : A → Option (Palette n)) (u : A → X n → ℤ) (a : A) (x : X n) :=
  u a (go (k a) x)

theorem mpush (k : A → Option (Palette n)) {u : A → X n → ℤ}
    (m : ∀ a, Measurable (u a)) (a : A) : Measurable (push k u a) :=
  (m a).comp (go_cont (k a)).measurable

def part (c : Option (Palette n)) (u : X n → ℤ) (i : Palette n) (x : X n) : ℤ :=
  if c = some i then if turn i x = x then 0 else u x else 0

def still (c : Option (Palette n)) (u : X n → ℤ) (x : X n) : ℤ :=
  if go c x = x then u x else 0

theorem part_total (c : Option (Palette n)) (u : X n → ℤ) (x : X n) :
    (∑ i ∈ (star x).activeSet, part c u i x) + still c u x = u x ∧
    (∑ i ∈ (star x).activeSet, part c u i (turn i x)) + still c u x = u (go c x) := by
  cases c with
  | none => simp [part,still,go]
  | some i =>
    have h : i ∈ (star x).activeSet ↔ turn i x ≠ x := by
      rw [Star.activeSet,Finset.mem_union,active]
      rfl
    by_cases e : turn i x = x
    · simp [part,still,go,h,e]
    · simp [part,still,go,h,e,invol i x,Ne.symm e]

variable [Fintype A] (k : A → Option (Palette n)) (u : A → X n → ℤ)

def mass (u : A → X n → ℤ) (x : X n) := ∑ a, u a x

def count : EdgeField n := fun i x => ∑ a, part (k a) (u a) i x

def wait (x : X n) := ∑ a, still (k a) (u a) x

def sends (p : EdgeField n) (x : X n) := ∑ i ∈ (star x).activeSet, p i x

def receives (p : EdgeField n) (x : X n) :=
  ∑ i ∈ (star x).activeSet, p i (turn i x)

theorem conservation (x : X n) :
    sends (count k u) x + wait k u x = mass u x ∧
    receives (count k u) x + wait k u x = mass (push k u) x := by
  constructor
  · unfold sends count wait mass
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (part_total (k a) (u a) x).1
  · unfold receives count wait mass
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (part_total (k a) (u a) x).2

theorem measurable_count (mu : ∀ a, Measurable (u a)) (i : Palette n) :
    Measurable (count k u i) := by
  have m (a : A) : Measurable (part (k a) (u a) i) := by
    unfold part
    split
    · exact measurable_const.ite
        (measurableSet_eq_fun (continuous_turn i).measurable measurable_id) (mu a)
    · exact measurable_const
  suffices h : ∀ s : Finset A,
      Measurable (fun x => ∑ a ∈ s, part (k a) (u a) i x) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (m a).add ih

theorem nonneg_count (hu : ∀ a x, 0 ≤ u a x) (i : Palette n) (x : X n) :
    0 ≤ count k u i x := by
  apply Finset.sum_nonneg
  intro a _
  unfold part
  split
  · split
    · exact le_rfl
    · exact hu _ _
  · exact le_rfl

theorem nonneg_wait (hu : ∀ a x, 0 ≤ u a x) (x : X n) :
    0 ≤ wait k u x := by
  apply Finset.sum_nonneg
  intro a _
  unfold still
  split
  · exact hu _ _
  · exact le_rfl

theorem skip_count (hk : ∀ a, k a = none) (i : Palette n) (x : X n) :
    count k u i x = 0 := by simp [count,part,hk]

theorem div_eq (F M L : EdgeField n) (x : X n) :
    div (shortNet F M L) x =
      sends F x + sends M x + sends L x -
        (receives F x + receives M x + receives L x) := by
  rw [← sum_value]
  have e (i : Palette n) :
      value (shortNet F M L) i ((star x).role i) x =
        F i x + M i x + L i x -
          (F i (turn i x) + M i (turn i x) + L i (turn i x)) := by
    unfold value
    split
    · rw [shortNet,neg_sub]
    · rw [shortNet,invol i x]
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,sends,receives]

end Paper7.TreeGame.Short
