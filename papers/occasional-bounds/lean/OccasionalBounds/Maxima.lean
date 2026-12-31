import OccasionalBounds.Basic

/-! # Section 1. Coherent bounds from finite-class maxima -/

noncomputable section
open Filter Set
open scoped Classical

namespace OccasionalBounds

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

namespace Maxima

/-- The finite set of values on the entire cell. -/
def values (P : Part X) (g : X → ℕ) (x : X) : Finset ℕ :=
  ((P.fin x).image g).toFinset

theorem mem_values (P : Part X) (g : X → ℕ) (x : X) (k : ℕ) :
    k ∈ values P g x ↔ ∃ y, P.r x y ∧ g y = k :=
  Set.Finite.mem_toFinset _

theorem measurable_values (D : Listing E) (P : Part X) (sub : ∀ x y, P.r x y → E.r x y)
    {g : X → ℕ} (mg : Measurable g) : Measurable (values P g) := by
  refine measurable_finset_iff.mpr fun k => ?_
  have e : (fun x => k ∈ values P g x) = fun x => ∃ y, E.r x y ∧ P.r x y ∧ g y = k := by
    funext x
    apply propext
    rw [mem_values]
    exact ⟨fun ⟨y, h, hy⟩ => ⟨y, sub x y h, h, hy⟩, fun ⟨y, _, h⟩ => ⟨y, h⟩⟩
  rw [e]
  exact D.some measurable_id fun _ hy =>
    (P.test.comp (measurable_id.prodMk hy)).and ((mg.comp hy).eq measurable_const)

theorem values_eq (P : Part X) (g : X → ℕ) {x y : X} (h : P.r x y) :
    values P g x = values P g y := by
  ext k
  rw [mem_values, mem_values]
  exact ⟨fun ⟨z, hz, he⟩ => ⟨z, P.iseqv.trans (P.iseqv.symm h) hz, he⟩,
    fun ⟨z, hz, he⟩ => ⟨z, P.iseqv.trans h hz, he⟩⟩

/-- Theorem A, reverse construction. -/
def bound (H : Chain X) (f : X → Seq) (x : X) (n : ℕ) : ℕ :=
  (values (H.stage n) (fun y => f y n) x).sup id + 1

theorem lt_bound (H : Chain X) (f : X → Seq) (x y : X) (n : ℕ) (hy : (H.stage n).r x y) :
    f y n < bound H f x n := by
  have h : f y n ∈ values (H.stage n) (fun z => f z n) x :=
    (mem_values _ _ _ _).mpr ⟨y, hy, rfl⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) h)

theorem bound_coherent (D : Listing E) (H : Chain X)
    (hH : ∀ x y, E.r x y ↔ ∃ n, (H.stage n).r x y)
    {f : X → Seq} (mf : Measurable f) : Coherent E (bound H f) := by
  constructor
  · refine Measurable.of_eval fun n => ?_
    have sub : ∀ x y, (H.stage n).r x y → E.r x y :=
      fun x y h => (hH x y).mpr ⟨n, h⟩
    exact (measurable_of_countable fun t : Finset ℕ => t.sup id + 1).comp
      (measurable_values D (H.stage n) sub (mf.eval (a := n)))
  · intro x y hxy
    obtain ⟨m, hm⟩ := (hH x y).mp hxy
    refine eventually_atTop.mpr ⟨m, fun n hn => ?_⟩
    unfold bound
    rw [values_eq _ _ (H.later hn hm)]

/-- The first `n + 1` list entries contribute at coordinate `n`. -/
def listMax (f : ℕ → X → Seq) (x : X) (n : ℕ) : ℕ :=
  Finset.univ.sup fun i : Fin (n + 1) => f i.val x n

theorem measurable_listMax {f : ℕ → X → Seq} (mf : ∀ i, Measurable (f i)) :
    Measurable (listMax f) := by
  refine Measurable.of_eval fun n => ?_
  have hm : Measurable fun x (i : Fin (n + 1)) => f i.val x n :=
    Measurable.of_eval fun i => (mf i.val).eval
  exact (measurable_of_countable fun a : Fin (n + 1) → ℕ => Finset.univ.sup a).comp hm

omit [MeasurableSpace X] in
theorem le_listMax (f : ℕ → X → Seq) (x : X) (i n : ℕ) (hi : i ≤ n) :
    f i x n ≤ listMax f x n := by
  let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  exact Finset.le_sup (f := fun k : Fin (n + 1) => f k.val x n) (Finset.mem_univ j)

theorem beats_of_eventual_lt {v w : Seq} (h : ∀ᶠ n in atTop, w n < v n) : Beats v w := by
  intro hle
  obtain ⟨n, hn, hn'⟩ := (h.and hle).exists
  exact not_lt_of_ge hn' hn

end Maxima

open Maxima

/-- Section 1. A coherent maximum beats any one prescribed Borel function everywhere. -/
theorem strictBound (D : Listing E) (h : Hyperfinite E) {f : X → Seq} (mf : Measurable f) :
    ∃ b, Coherent E b ∧ ∀ x n, f x n < b x n := by
  obtain ⟨H, hH⟩ := h
  exact ⟨bound H f, bound_coherent D H hH mf,
    fun x n => lt_bound H f x x n ((H.stage n).iseqv.refl x)⟩

/-- Corollary 1, reverse implication. The maxima work for arbitrary lists. -/
theorem strictListBound (D : Listing E) (h : Hyperfinite E)
    (f : ℕ → X → Seq) (mf : ∀ i, Measurable (f i)) :
    ∃ b, Coherent E b ∧ ∀ x i, ∀ᶠ n in atTop, f i x n < b x n := by
  obtain ⟨b, hb, hlt⟩ := strictBound D h (measurable_listMax mf)
  refine ⟨b, hb, fun x i => ?_⟩
  exact (eventually_ge_atTop i).mono fun n hn =>
    lt_of_le_of_lt (le_listMax f x i n hn) (hlt x n)

theorem hyperfinite_nonDomination (D : Listing E) (h : Hyperfinite E) : NonDomination E := by
  intro f mf _
  obtain ⟨b, hb, hlt⟩ := strictListBound D h f mf
  exact ⟨b, hb, fun x i => beats_of_eventual_lt (hlt x i)⟩

/-- Section 1, comparison with Borel boundedness. -/
theorem hyperfinite_bounded (D : Listing E) (h : Hyperfinite E) : Bounded E := by
  intro f mf
  obtain ⟨b, hb, hlt⟩ := strictBound D h mf
  exact ⟨b, hb, fun x => Eventually.of_forall fun n => (hlt x n).le⟩

/-- A bound for the successor of the finite list maximum beats each entry. -/
theorem bounded_nonDomination (h : Bounded E) : NonDomination E := by
  intro f mf _
  have mg : Measurable fun x n => listMax f x n + 1 :=
    Measurable.of_eval fun n =>
      (measurable_of_countable Nat.succ).comp ((measurable_listMax mf).eval (a := n))
  obtain ⟨b, hb, hle⟩ := h _ mg
  refine ⟨b, hb, fun x i => beats_of_eventual_lt ?_⟩
  exact ((eventually_ge_atTop i).and (hle x)).mono fun n hn =>
    lt_of_le_of_lt (le_listMax f x i n hn.1) hn.2

end OccasionalBounds
