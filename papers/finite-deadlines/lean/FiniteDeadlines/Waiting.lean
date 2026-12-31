import FiniteDeadlines.Tails

/-! §4.4. On one piece with a fixed threshold and fixed subrelation, the
first successful stage is Borel. A coherent bound gives eventual success. -/

namespace FiniteDeadlines
open Filter
open scoped Classical

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
variable {F : ℕ → Setoid X}

/-- For a fixed sample all pairs equivalent in the union have met by a common stage. -/
theorem limit_score (h : Tower G F) (μ : Sample G) (x : X) :
    ∃ j, μ.M h.limit x = μ.M (F j) x := by
  let pairs := μ.support ×ˢ μ.support
  let p (a : G × G) (n : ℕ) :=
    h.limit (a.1 • x) (a.2 • x) → F n (a.1 • x) (a.2 • x)
  have ex (a) (_ : a ∈ pairs) : ∃ n, p a n := by
    by_cases e : h.limit (a.1 • x) (a.2 • x)
    · obtain ⟨n, hn⟩ := e
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun r => (e r).elim⟩
  obtain ⟨j, hj⟩ := common_stage pairs.finite_toSet p (fun _ _ _ le u r => h.inc le (u r)) ex
  refine ⟨j, le_antisymm ((μ.M_le_iff h.limit x _).mpr ?_)
    (μ.coarsen (F j) x h.limit (fun {_ _} r => ⟨j, r⟩)).1⟩
  intro g
  have eq : μ.mass x (cell h.limit (g.val • x)) = μ.mass x (cell (F j) (g.val • x)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have pair : (g.val, a) ∈ pairs := Finset.mem_product.mpr ⟨g.property, ha⟩
    have iff : a • x ∈ cell h.limit (g.val • x) ↔ a • x ∈ cell (F j) (g.val • x) :=
      ⟨hj _ pair, fun r => ⟨j, r⟩⟩
    simp only [iff]
  rw [eq]
  exact (μ.M_le_iff (F j) x _).mp le_rfl g

variable [MeasurableConstSMul G X]

/-- The first successful index, with zero as the default if there is no success. -/
theorem waiting_time (h : Tower G F) (μ : Sample G) (β : ℝ) :
    ∃ f : X → ℕ, Measurable f ∧ ∀ x,
      (β ≤ μ.M h.limit x → ∀ j, f x ≤ j ↔ β ≤ μ.M (F j) x) ∧
      (μ.M h.limit x < β → f x = 0) := by
  let test (x : X) (j : ℕ) := β ≤ μ.M (F j) x ∨ ∀ i, ¬ β ≤ μ.M (F i) x
  have ex (x) : ∃ j, test x j := by
    by_cases e : ∃ i, β ≤ μ.M (F i) x
    · obtain ⟨i, hi⟩ := e
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr (not_exists.mp e)⟩
  have hm (j) : Measurable fun x => β ≤ μ.M (F j) x :=
    measurable_const.le' (μ.measurable_scores _ (h.test j)).1
  refine ⟨fun x => Nat.find (ex x), measurable_find ex (fun j =>
    ((hm j).or (Measurable.forall fun i => (hm i).not)).setOf), ?_⟩
  intro x
  constructor
  · intro ok j
    refine ⟨fun le => ?_, fun hj => Nat.find_min' (ex x) (Or.inl hj)⟩
    rcases Nat.find_spec (ex x) with good | never
    · exact good.trans (μ.coarsen _ x _ (fun {_ _} r => h.inc le r)).1
    · obtain ⟨i, hi⟩ := limit_score h μ x
      exact (never i (hi ▸ ok)).elim
  · intro low
    apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' (ex x) (Or.inr fun i good =>
      low.not_ge (good.trans (μ.coarsen (F i) x h.limit (fun {_ _} r => ⟨i, r⟩)).1))

/-- Corollary 7, reduction on a fixed piece. A single bound on the specified
waiting times yields increasing deadlines with eventual score at least β. -/
theorem waiting_reduction (h : Tower G F) (μ : ℕ → Sample G) (β : ℝ)
    (good : ∀ x, ∀ᶠ n in atTop, β ≤ (μ n).M h.limit x) :
    ∃ f : ℕ → X → ℕ, (∀ n, Measurable (f n)) ∧
      (∀ n x, (β ≤ (μ n).M h.limit x → ∀ j, f n x ≤ j ↔ β ≤ (μ n).M (F j) x) ∧
        ((μ n).M h.limit x < β → f n x = 0)) ∧
      ∀ b : ℕ → X → ℕ, (∀ n, Measurable (b n)) → Agrees G b →
        (∀ x, ∀ᶠ n in atTop, f n x ≤ b n x) →
        ∃ t : ℕ → X → ℕ, (∀ n, Measurable (t n)) ∧
          (∀ x, StrictMono fun n => t n x) ∧ Agrees G t ∧
          ∀ x, ∀ᶠ n in atTop, β ≤ (μ n).M (F (t n x)) x := by
  choose f hm spec using fun n => waiting_time h (μ n) β
  refine ⟨f, hm, spec, ?_⟩
  intro b hb a le
  obtain ⟨t, ht, inc, ag, hle⟩ := increasing_deadlines hb a
  exact ⟨t, ht, inc, ag, fun x => ((good x).and (le x)).mono fun n hn =>
    ((spec n x).1 hn.1 _).mp (hn.2.trans (hle n x))⟩

end FiniteDeadlines
