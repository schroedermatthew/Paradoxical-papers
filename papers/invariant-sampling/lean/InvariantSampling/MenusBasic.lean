import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Pairing

/-!
# Invariant sampling, Section 3: smoothness supplies invariant answers

Coordinates start at zero in Lean. Coordinate n has time n+1 in the paper, and
k n denotes the menu bound there. An alphabet of cardinal d n is named by Fin (d n).
-/

namespace InvariantSampling.Menus

open Filter
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X]

/-- A sequence of Borel maps enumerating every equivalence class. -/
structure Enumeration (E : Setoid X) (T : ℕ → X → X) : Prop where
  measurable : ∀ i, Measurable (T i)
  enumerate : ∀ x y, E.r x y ↔ ∃ i, T i x = y

/-- Smoothness in its Borel representative form for countable Borel relations. -/
def Smooth (E : Setoid X) : Prop :=
  ∃ r : X → X, Measurable r ∧ (∀ x, E.r x (r x)) ∧ ∀ x y, E.r x y → r x = r y

/-- Eventually equal sequences, including products with varying alphabets. -/
def SameTail {A : ℕ → Type*} (x y : ∀ n, A n) : Prop := ∀ᶠ n in atTop, x n = y n

/-- The nonsmooth branch of the Glimm–Effros dichotomy, used as an explicit input. -/
def GlimmEffros (E : Setoid X) : Prop :=
  ¬Smooth E → ∃ f : (ℕ → Bool) → X, Measurable f ∧ Function.Injective f ∧
    ∀ x y, E.r (f x) (f y) ↔ SameTail x y

/-- A list problem, with its size bound expressed without division. -/
structure IsProblem (d : ℕ → ℕ) (W : ∀ n, X → Finset (Fin (d n))) : Prop where
  positive : ∀ n, 0 < d n
  measurable : ∀ n, Measurable (W n)
  small : ∀ n x, (W n x).card * 2 ^ (n+1) ≤ d n

/-- The second condition of Theorem B. -/
def Answers (E : Setoid X) : Prop :=
  ∀ (d : ℕ → ℕ) (W : ∀ n, X → Finset (Fin (d n))), IsProblem d W →
  ∃ s : ∀ n, X → Fin (d n), (∀ n, Measurable (s n)) ∧
    (∀ n x y, E.r x y → s n x = s n y) ∧
    ∀ x, ∃ y, E.r x y ∧ ∃ᶠ n in atTop, s n y ∉ W n y

/-- The third condition. The attempt j and the point y come before infinitely many times. -/
def MenusWork (E : Setoid X) (k : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ → ℕ) (W : ∀ n, X → Finset (Fin (d n))), IsProblem d W →
  ∃ M : ℕ → ∀ n, X → Finset (Fin (d n)), (∀ j n, Measurable (M j n)) ∧
    (∀ j n x y, E.r x y → M j n x = M j n y) ∧
    (∀ j n x, (M j n x).card ≤ k n) ∧
    ∀ x, ∃ j y, E.r x y ∧ ∃ᶠ n in atTop, ∃ a ∈ M j n y, a ∉ W n y

/-- A union of at most n lists of size at most b has size at most n b. -/
lemma union_bound {I A : Type*} [DecidableEq A] (s : Finset I) (W : I → Finset A)
    {n b : ℕ} (hs : s.card ≤ n) (hw : ∀ i, (W i).card ≤ b) :
    (s.biUnion W).card ≤ n * b := by
  calc
    _ ≤ ∑ i ∈ s, (W i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, b := Finset.sum_le_sum (fun i _ => hw i)
    _ = s.card * b := by simp
    _ ≤ n * b := Nat.mul_le_mul_right _ hs

private lemma exists_free {n d : ℕ} (hd : 0 < d)
    (w : Fin (n+1) → Finset (Fin d))
    (hw : ∀ i, (w i).card * 2 ^ (n+1) ≤ d) :
    (Finset.univ \ Finset.univ.biUnion w).Nonempty := by
  have hs : ∀ i, (w i).card ≤ d / 2 ^ (n+1) :=
    fun i => (Nat.le_div_iff_mul_le (by positivity)).mpr (hw i)
  have hlt : (n+1) * (d / 2 ^ (n+1)) < d := by
    by_cases hz : d / 2 ^ (n+1) = 0
    · simpa [hz] using hd
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := n+1))
      (Nat.pos_of_ne_zero hz)
    exact hlt.trans_le (Nat.mul_div_le d _)
  have hcard := (union_bound Finset.univ w (n := n+1) (by simp) hs).trans_lt hlt
  by_contra h
  have hall : Finset.univ ⊆ Finset.univ.biUnion w := by
    intro a ha
    by_contra hna
    exact h ⟨a, Finset.mem_sdiff.mpr ⟨ha,hna⟩⟩
  have hh := Finset.card_le_card hall
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  exact (Nat.not_le_of_gt hcard) hh

private noncomputable def pick {n d : ℕ} (hd : 0 < d)
    (w : Fin (n+1) → Finset (Fin d)) : Fin d :=
  if h : (Finset.univ \ Finset.univ.biUnion w).Nonempty then
    (Finset.univ \ Finset.univ.biUnion w).min' h
  else ⟨0,hd⟩

private lemma pick_avoids {n d : ℕ} (hd : 0 < d)
    (w : Fin (n+1) → Finset (Fin d))
    (hw : ∀ i, (w i).card * 2 ^ (n+1) ≤ d) (i : Fin (n+1)) :
    pick hd w ∉ w i := by
  have he := exists_free hd w hw
  unfold pick
  simp only [he, ↓reduceDIte]
  intro hm
  exact (Finset.mem_sdiff.mp (Finset.min'_mem _ he)).2
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩)

/-- Section 3, forward direction. The first available symbol works eventually at every point. -/
theorem smooth_eventually {E : Setoid X} {T : ℕ → X → X} (hT : Enumeration E T)
    (hE : Smooth E) {d : ℕ → ℕ} {W : ∀ n, X → Finset (Fin (d n))} (hw : IsProblem d W) :
    ∃ s : ∀ n, X → Fin (d n), (∀ n, Measurable (s n)) ∧
      (∀ n x y, E.r x y → s n x = s n y) ∧
      ∀ x, ∀ᶠ n in atTop, s n x ∉ W n x := by
  obtain ⟨r,hr,hrE,hrc⟩ := hE
  let w (n : ℕ) (x : X) (i : Fin (n+1)) := W n (T i.val (r x))
  refine ⟨fun n x => pick (hw.positive n) (w n x), ?_, ?_, ?_⟩
  · intro n
    have mw : Measurable (w n) := Measurable.of_eval fun i =>
      (hw.measurable n).comp ((hT.measurable i.val).comp hr)
    exact (measurable_of_countable (pick (n := n) (hw.positive n))).comp mw
  · intro n x y hxy
    simp only [w, hrc x y hxy]
  · intro x
    obtain ⟨i,hi⟩ := (hT.enumerate (r x) x).mp (E.symm (hrE x))
    refine eventually_atTop.mpr ⟨i, fun n hn => ?_⟩
    have h := pick_avoids (hw.positive n) (w n x) (fun _ => hw.small n _) ⟨i, by omega⟩
    have eq : w n x ⟨i, by omega⟩ = W n x := by simp [w, hi]
    rw [eq] at h
    exact h

/-- Theorem B, (1) implies (2). -/
theorem theoremB_12 {E : Setoid X} {T : ℕ → X → X} (hT : Enumeration E T)
    (hs : Smooth E) : Answers E := by
  intro d W hw
  obtain ⟨s,ms,inv,good⟩ := smooth_eventually hT hs hw
  exact ⟨s, ms, inv, fun x => ⟨x,E.refl x,(good x).frequently⟩⟩

/-- Theorem B, (2) implies (3) by repeating one singleton menu. -/
theorem theoremB_23 {E : Setoid X} {k : ℕ → ℕ} (hk : ∀ n, 0 < k n)
    (hs : Answers E) : MenusWork E k := by
  intro d W hw
  obtain ⟨s,ms,inv,good⟩ := hs d W hw
  refine ⟨fun _ n x => {s n x}, ?_, ?_, ?_, ?_⟩
  · intro _ n
    exact (measurable_of_countable (fun a : Fin (d n) => ({a} : Finset _))).comp (ms n)
  · intro _ n x y hxy
    simp only [inv n x y hxy]
  · intro _ n _
    simpa using (show 1 ≤ k n from hk n)
  · intro x
    obtain ⟨y,hy,hgood⟩ := good x
    exact ⟨0,y,hy,hgood.mono fun n hn => ⟨s n y,Finset.mem_singleton_self _,hn⟩⟩

end InvariantSampling.Menus
