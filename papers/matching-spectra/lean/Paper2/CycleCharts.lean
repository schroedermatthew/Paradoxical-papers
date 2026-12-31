import Mathlib.Logic.Equiv.Fin.Rotate
import Paper2.Chart

/-!
# Paper 2, Appendix A.1. Countably many Borel charts for simple cycles

A simple cycle has distinct positions and different consecutive colors.
This includes two parallel edges. Number the positions in any cyclic order.
Record a word from a common root to each position, together with a finite
binary prefix for that position. Distinct prefixes separate the full image
sets in each chart, including across different roots of that chart.
-/

namespace Paper2

open Marks

variable {P I : Type*} {τ : I → P → P}

/-- A vertex on a simple cycle, allowing a two-edge cycle with different
colors. The cyclic order visits every position. -/
def OnSimpleCycle (τ : I → P → P) (x : P) : Prop :=
  ∃ (n : ℕ) (v : Fin n → P) (s : Equiv.Perm (Fin n)) (c : Fin n → I),
    Function.Injective v ∧ x ∈ Set.range v ∧
    (∀ i j, ∃ k : ℕ, (s^[k]) i = j) ∧
    (∀ i, c (s i) ≠ c i) ∧ (∀ i, τ (c i) (v i) = v (s i))

namespace CycleCharts

private theorem reverse_walk (hi : ∀ i, Function.Involutive (τ i)) (w : List I) (x : P) :
    walk τ w.reverse (walk τ w x) = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, walk_append]
    change walk τ w.reverse (τ i (τ i (walk τ w x))) = x
    rw [hi i, ih]

/-- The edge equations in the cyclic listing already give the required words. -/
theorem cycle_words {n : ℕ} {v : Fin n → P} {s : Equiv.Perm (Fin n)} {c : Fin n → I}
    (hs : ∀ i j, ∃ k : ℕ, (s^[k]) i = j) (he : ∀ i, τ (c i) (v i) = v (s i))
    (i j : Fin n) : ∃ w : List I, walk τ w (v i) = v j := by
  obtain ⟨k, rfl⟩ := hs i j
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨c ((s^[k]) i) :: w, ?_⟩
    change τ _ (walk τ w (v i)) = _
    rw [hw, he, Function.iterate_succ_apply']

/-- A common prefix length suffices for all positions of a finite simple cycle. -/
private theorem prefix_length {n : ℕ} (a : Fin n → ℕ → Bool) (ha : Function.Injective a) :
    ∃ m : ℕ, Function.Injective (fun i (j : Fin m) => a i j.val) := by
  have hp : ∀ p : Fin n × Fin n, ∃ k, p.1 ≠ p.2 → a p.1 k ≠ a p.2 k := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨0, fun he => (he h).elim⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (ha.ne h)
    exact ⟨k, fun _ => hk⟩
  choose k hk using hp
  refine ⟨Finset.univ.sup k + 1, fun i j he => ?_⟩
  by_contra hn
  exact hk (i,j) hn (congrFun he ⟨k (i,j),
    Nat.lt_succ_of_le (Finset.le_sup (f := k) (Finset.mem_univ _))⟩)

/-- This code involves only countably many choices, even when P is uncountable.
The empty code supplies an empty chart for a graph without colors. -/
structure Pattern (I : Type*) where
  n : ℕ
  m : ℕ
  s : Equiv.Perm (Fin n)
  c : Fin n → I
  w : Fin n → List I
  label : Fin n → Fin m → Bool
  orbit : ∀ i j, ∃ k : ℕ, (s^[k]) i = j
  distinct : ∀ i, c (s i) ≠ c i
  separate : Function.Injective label

instance [Countable I] : Countable (Pattern I) := by
  let f : Pattern I → Σ n m : ℕ, Equiv.Perm (Fin n) × (Fin n → I) ×
      (Fin n → List I) × (Fin n → Fin m → Bool) :=
    fun t => ⟨t.n, t.m, t.s, t.c, t.w, t.label⟩
  apply Function.Injective.countable (f := f)
  rintro ⟨n, m, s, c, w, l, _, _, _⟩ ⟨n', m', s', c', w', l', _, _, _⟩ h
  simp only [f, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

instance : Nonempty (Pattern I) :=
  ⟨⟨0, 0, Equiv.refl _, Fin.elim0, Fin.elim0, Fin.elim0,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

variable [MeasurableSpace P]

private def wordEquiv (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i))
    (w : List I) : P ≃ᵐ P where
  toFun := walk τ w
  invFun := walk τ w.reverse
  left_inv := reverse_walk hi w
  right_inv := fun x => by simpa using reverse_walk hi w.reverse x
  measurable_toFun := measurable_walk hm _
  measurable_invFun := measurable_walk hm _

variable (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i))
  (code : P → ℕ → Bool) (hc : Measurable code) (hinj : Function.Injective code)

private def roots (τ : I → P → P) (code : P → ℕ → Bool) (t : Pattern I) : Set P :=
  {x | (∀ i, τ (t.c i) (walk τ (t.w i) x) = walk τ (t.w (t.s i)) x) ∧
    ∀ i (j : Fin t.m), code (walk τ (t.w i) x) j.val = t.label i j}

include hm hc hinj in
private theorem roots_measurable (t : Pattern I) : MeasurableSet (roots τ code t) := by
  simp only [roots, ← hinj.eq_iff, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · exact measurableSet_eq_fun (hc.comp ((hm _).comp (measurable_walk hm _)))
      (hc.comp (measurable_walk hm _))
  · exact measurableSet_eq_fun ((measurable_pi_apply _).comp (hc.comp (measurable_walk hm _)))
      measurable_const

private def chart (t : Pattern I) : Chart τ where
  n := t.n
  D := roots τ code t
  borel := roots_measurable hm code hc hinj t
  e i := wordEquiv hm hi (t.w i)
  disjoint := by
    intro i j h
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    change walk τ (t.w j) y = walk τ (t.w i) x at he
    apply h
    apply t.separate
    ext a
    rw [← hx.2 i a, ← hy.2 j a, he]
  next := t.s
  c := t.c
  distinct := t.distinct
  step := fun i x hx => hx.1 i
  connected := fun i j x hx => cycle_words t.orbit hx.1 i j

end CycleCharts

open CycleCharts

variable [MeasurableSpace P] [MeasurableSpace.CountablySeparated P] [Countable I]

/-- Countably many charts cover exactly the vertices on finite simple cycles.
An arbitrary countable alphabet works. Every oriented cycle has a listing
inside a chart, without first choosing a canonical orientation or root. -/
theorem exists_cycle_charts (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i)) :
    ∃ C : ℕ → Chart τ, ∀ x, OnSimpleCycle τ x ↔
      ∃ n i, x ∈ (C n).e i '' (C n).D := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated P
  obtain ⟨f, hf⟩ := exists_surjective_nat (Pattern I)
  let B := chart hm hi code hc hinj
  refine ⟨B ∘ f, fun x => ?_⟩
  constructor
  · rintro ⟨n, v, s, c, hv, ⟨a, rfl⟩, hs, hd, he⟩
    choose w hw using fun j => cycle_words hs he a j
    obtain ⟨m, hsep⟩ := prefix_length (code ∘ v) (hinj.comp hv)
    let t : Pattern I :=
      ⟨n, m, s, c, w, fun i j => code (v i) j.val, hs, hd, hsep⟩
    have hD : v a ∈ (B t).D := by
      change v a ∈ roots τ code t
      constructor
      · intro i
        change τ (c i) (walk τ (w i) (v a)) = walk τ (w (s i)) (v a)
        rw [hw, hw, he]
      · intro i j
        change code (walk τ (w i) (v a)) j.val = code (v i) j.val
        rw [hw]
    have hx : ∃ i, v a ∈ (B t).e i '' (B t).D := ⟨a, v a, hD, hw a⟩
    obtain ⟨k, hk⟩ := hf t
    rw [← hk] at hx
    exact ⟨k, hx⟩
  · rintro ⟨k, i, y, hy, rfl⟩
    let t := f k
    refine ⟨t.n, fun j => (B t).e j y, t.s, t.c, ?_, ⟨i, rfl⟩, t.orbit,
      t.distinct, fun j => (B t).step j y hy⟩
    intro a b hab
    by_contra hne
    exact Set.disjoint_left.mp ((B t).disjoint hne) ⟨y, hy, hab⟩ ⟨y, hy, rfl⟩

/-- The cycle locus is Borel, including in the presence of parallel edges. -/
theorem measurable_cycle_locus (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i)) :
    MeasurableSet {x | OnSimpleCycle τ x} := by
  obtain ⟨C, hC⟩ := exists_cycle_charts hm hi
  have he : {x | OnSimpleCycle τ x} = ⋃ n, ⋃ i, (C n).e i '' (C n).D := by
    ext x
    simp only [Set.mem_ofPred_eq, hC, Set.mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i =>
    ((C n).e i).measurableSet_image.mpr (C n).borel

/-- A nonempty closed walk in the color multigraph without immediate reversal.
Only the first `N` steps of the sequences are used. Parallel edges are allowed. -/
def HasReducedReturn (τ : I → P → P) (x : P) : Prop :=
  ∃ (N : ℕ) (v : ℕ → P) (c : ℕ → I), 0 < N ∧ v 0 = x ∧ v N = x ∧
    (∀ j < N, τ (c j) (v j) = v (j + 1) ∧ v (j + 1) ≠ v j) ∧
    (∀ j, j + 1 < N → c (j + 1) ≠ c j)

omit [MeasurableSpace P] [MeasurableSpace.CountablySeparated P] [Countable I] in
/-- The shortest positive segment with repeated endpoints is a simple cycle.
The only possible reversal at the join would identify the second and last
vertices. In length two the two edge colors already differ by hypothesis. -/
theorem HasReducedReturn.reaches_cycle {x : P} (h : HasReducedReturn τ x)
    (hi : ∀ i, Function.Involutive (τ i)) : ∃ w, OnSimpleCycle τ (walk τ w x) := by
  classical
  obtain ⟨N, v, c, hN, rfl, hv, he, hd⟩ := h
  let repeats := fun m : ℕ => ∃ a, a + (m + 1) ≤ N ∧ v (a + (m + 1)) = v a
  have hsome : ∃ m, repeats m := by
    refine ⟨N - 1, 0, ?_, ?_⟩
    · omega
    · rw [zero_add, Nat.sub_add_cancel hN]
      exact hv
  let m := Nat.find hsome
  obtain ⟨a, ha, heq⟩ : repeats m := Nat.find_spec hsome
  have hp : 0 < m := by
    by_contra hm
    rw [show m = 0 by omega] at heq
    exact (he a (by omega)).2 heq
  let V : Fin (m+1) → P := fun i => v (a + i.val)
  let C : Fin (m+1) → I := fun i => c (a + i.val)
  have inj : Function.Injective V := by
    have sep : ∀ i j : Fin (m+1), i.val < j.val → V i ≠ V j := by
      intro i j hij hij'
      have hrep : repeats (j.val - i.val - 1) := by
        refine ⟨a + i.val, by omega, ?_⟩
        rw [show a + i.val + (j.val - i.val - 1 + 1) = a + j.val by omega]
        exact hij'.symm
      have hmin : m ≤ j.val - i.val - 1 := Nat.find_min' hsome hrep
      omega
    intro i j h
    rcases lt_trichotomy i.val j.val with h' | h' | h'
    · exact (sep i j h' h).elim
    · exact Fin.ext h'
    · exact (sep j i h' h.symm).elim
  have step (i : Fin (m+1)) : τ (C i) (V i) = V (finRotate (m+1) i) := by
    unfold V C
    rw [(he (a + i.val) (by omega)).1, coe_finRotate]
    split
    · rename_i hi
      subst i
      rw [Fin.val_last, add_zero, Nat.add_assoc]
      exact heq
    · rw [Nat.add_assoc]
  have different (i : Fin (m+1)) : C (finRotate (m+1) i) ≠ C i := by
    by_cases hil : i = Fin.last m
    · subst i
      rw [finRotate_last]
      intro hec
      have hs : τ (C 0) (V (Fin.last m)) = V 0 := by rw [hec, step, finRotate_last]
      have hsame : V (Fin.last m) = V (finRotate (m+1) 0) := by
        rw [← step, ← hs]
        exact (hi _ _).symm
      have hpos : (0 : Fin (m+1)) ≠ Fin.last m := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_zero, Fin.val_last] at this
        omega
      have hv := congrArg Fin.val (inj hsame)
      rw [Fin.val_last, coe_finRotate_of_ne_last hpos, Fin.val_zero] at hv
      change c (a + 0) = c (a + m) at hec
      rw [add_zero, hv] at hec
      exact hd a (by omega) hec.symm
    · have hlt : i.val ≠ m := fun h => hil (Fin.ext h)
      unfold C
      rw [coe_finRotate_of_ne_last hil, ← Nat.add_assoc]
      exact hd _ (by omega)
  have reach (j : ℕ) (hj : j ≤ N) : ∃ w, walk τ w (v 0) = v j := by
    induction j with
    | zero => exact ⟨[], rfl⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      refine ⟨c j :: w, ?_⟩
      change τ _ (walk τ w (v 0)) = _
      rw [hw, (he j hj).1]
  obtain ⟨w, hw⟩ := reach a (by omega)
  refine ⟨w, m+1, V, finRotate _, C, inj, ⟨0, hw.symm⟩, ?_, different, step⟩
  intro i j
  refine ⟨(j-i).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
  abel

/-- Input to the disjoint selection step of Appendix A.1. -/
theorem charts_of_reduced_returns (hm : ∀ i, Measurable (τ i))
    (hi : ∀ i, Function.Involutive (τ i)) (hr : ∀ x, HasReducedReturn τ x) :
    ∃ C : ℕ → Chart τ, ∀ x, ∃ w n i, walk τ w x ∈ (C n).e i '' (C n).D := by
  obtain ⟨C, hc⟩ := exists_cycle_charts hm hi
  refine ⟨C, fun x => ?_⟩
  obtain ⟨w, hw⟩ := (hr x).reaches_cycle hi
  exact ⟨w, (hc _).mp hw⟩

end Paper2
