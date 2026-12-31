import FiniteDeadlines.Tails
import Mathlib.Tactic.Linarith

/-! # §§4.2–4.3. Invariant Borel thresholds and point-dependent index bounds

One rational threshold suffices for each integer d. We choose the first d
whose test succeeds on every point of the orbit. The starting times can
depend on the point. The final index argument works at a single basepoint,
so it needs no common bound on d across the space.
-/

namespace FiniteDeadlines
open Filter MulAction
open scoped Classical

/-- A positive real lower limit supplies a positive eventual lower bound,
even when no uniform bound on the sequence was specified. -/
theorem positive_tail {u : ℕ → ℝ} (h : 0 < liminf u atTop) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ u n := by
  rw [liminf_eq] at h
  by_contra bad
  exact h.not_ge (Real.sSup_nonpos fun b hb => le_of_not_gt fun pos => bad ⟨b,pos,hb⟩)

/-- §4.2. Use β = 2/(d+2), leaving a margin of 1/(d+2) in (11).
The countable intersection below is over the orbit, before taking the least d.
It does not put a uniform deadline on the whole orbit. -/
theorem pieces (G : Type*) [Group G] [Countable G] {X : Type*} [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    (f : ℕ → X → ℝ) (hm : ∀ n, Measurable (f n))
    (low : ∀ x, 0 < liminf (fun n => f n x) atTop)
    (inv : ∀ x y, orbitRel G X x y →
      liminf (fun n => f n x) atTop = liminf (fun n => f n y) atTop) :
    ∃ d : X → ℕ, Measurable d ∧ (∀ ⦃x y⦄, orbitRel G X x y → d x = d y) ∧
      ∀ x, ∀ᶠ n in atTop, 2 / ((d x : ℝ)+2) ≤ f n x := by
  let test := fun (x : X) (d : ℕ) => ∀ g : G, ∀ᶠ n in atTop,
    2 / ((d:ℝ)+2) ≤ f n (g • x)
  have ex (x : X) : ∃ d, test x d := by
    let a := liminf (fun n => f n x) atTop
    have pos : 0 < a := low x
    obtain ⟨d,hd⟩ := exists_nat_gt (2 / a)
    have bnd : 2 / ((d:ℝ)+2) < a := by
      rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])]
      linarith [(div_lt_iff₀ pos).mp hd]
    refine ⟨d,fun g => ?_⟩
    have e : orbitRel G X (g • x) x := ⟨g,rfl⟩
    have h : 2 / ((d:ℝ)+2) < liminf (fun n => f n (g • x)) atTop := by
      rw [inv _ _ e]
      exact bnd
    rw [liminf_eq] at h
    by_contra bad
    apply h.not_ge
    exact Real.sSup_le (fun b hb => le_of_not_gt fun hb' =>
      bad (hb.mono fun n hn => hb'.le.trans hn)) (by positivity)
  have borel (d : ℕ) : MeasurableSet {x | test x d} := by
    simp only [test,eventually_atTop]
    exact (Measurable.forall fun g : G => Measurable.exists fun N : ℕ =>
      Measurable.forall fun n : ℕ => measurable_const.imp
        (measurable_const.le' ((hm n).comp (measurable_const_smul g)))).setOf
  have transfer {x y : X} (e : orbitRel G X x y) {d : ℕ} (ok : test y d) : test x d := by
    obtain ⟨a,rfl⟩ := e
    intro g
    rw [← mul_smul]
    exact ok (g*a)
  refine ⟨fun x => Nat.find (ex x), measurable_find ex borel, ?_, ?_⟩
  · intro x y e
    exact le_antisymm (Nat.find_min' (ex x) (transfer e (Nat.find_spec (ex y))))
      (Nat.find_min' (ex y) (transfer ((orbitRel G X).symm e) (Nat.find_spec (ex x))))
  intro x
  simpa only [one_smul] using Nat.find_spec (ex x) (1 : G)

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {F : ℕ → Setoid X}

/-- §4.3. For a fixed basepoint x, all the chosen representatives eventually
lie in the test at x. Hence only the bound at x enters the contradiction. -/
theorem index_of_local (h : Tower G F) (B : ℕ → X → Set X) (x : X) (d : ℕ)
    (covers : ∀ y, orbitRel G X x y → ∃ N, ∀ n ≥ N, y ∈ B n x)
    (overlap : ∃ N, ∀ n ≥ N, (cell (F n) '' B n x).encard ≤ ↑(d+1)) :
    (cell h.limit '' orbit G x).encard ≤ ↑(d+1) := by
  apply ENat.lt_natCast_add_one_iff.mp
  rw [← Nat.cast_add_one]
  by_contra! bad
  obtain ⟨a,ha,inj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp bad
  choose z hz eq using ha
  have inside : ∀ᶠ n in atTop, ∀ i, z i ∈ B n x :=
    eventually_all.mpr fun i =>
      eventually_atTop.mpr (covers _ ((orbitRel G X).symm (hz i)))
  obtain ⟨m,hm,upper⟩ := (inside.and (eventually_atTop.mpr overlap)).exists
  have lower : ↑(d+1+1) ≤ (cell (F m) '' B m x).encard := by
    apply (Set.le_encard_iff_exists_fin_injective _ _).mpr
    refine ⟨fun i => cell (F m) (z i), fun i => ⟨_,hm i,rfl⟩,?_⟩
    intro i j e
    change cell (F m) (z i) = cell (F m) (z j) at e
    have related : F m (z i) (z j) := by
      change z j ∈ cell (F m) (z i)
      rw [e]
      exact (F m).refl _
    exact inj ((eq i).symm.trans
      ((cell_eq (R := h.limit) (show h.limit (z i) (z j) from ⟨m,related⟩)).trans (eq j)))
  exact (Nat.not_succ_le_self _) (ENat.natCast_le_natCast.mp (lower.trans upper))

variable [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- Applying Lemma 6 only requires finiteness of each orbit's index. -/
theorem hyperfinite_of_local (h : Tower G F) (B : ℕ → X → Set X)
    (covers : ∀ x y, orbitRel G X x y → ∃ N, ∀ n ≥ N, y ∈ B n x)
    (overlap : ∀ x, ∃ d N : ℕ, ∀ n ≥ N, (cell (F n) '' B n x).encard ≤ ↑(d+1)) :
    Hyperfinite G X := by
  apply lemma6 h
  intro x
  obtain ⟨d,hd⟩ := overlap x
  exact (Set.encard_le_coe_iff_finite_ncard_le.mp
    (index_of_local h B x d (covers x) hd)).1

end FiniteDeadlines
