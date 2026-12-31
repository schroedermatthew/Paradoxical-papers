import Paper10.Turns
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Paper 10: Borel colorings and maximal independent sets

A locally finite Borel graph has a Borel coloring with countably many colors [KST99, Section 4]. Going through the colors and accepting
every vertex with no accepted neighbor gives a Borel maximal independent set. Both facts are used in Section 3.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {φ : X → ℝ}

/-- The points whose value `φ x` satisfies finitely many conditions `φ x < q` or `¬φ x < q`. -/
def Cell (φ : X → ℝ) (w : List (ℚ × Bool)) : Set X := {x | ∀ t ∈ w, φ x < t.1 ↔ t.2 = true}

/-- One of these sets separates a point from its neighbors. -/
theorem exists_cell (hφ : Injective φ) {x : X} (hfin : (G.neighborSet x).Finite) :
    ∃ w, x ∈ Cell φ w ∧ ∀ y, G.Adj x y → y ∉ Cell φ w := by
  classical
  choose! t ht1 ht2 using fun y (h : G.Adj x y) => exists_separating hφ h.ne
  refine ⟨hfin.toFinset.toList.map t, ?_, fun y hy h => ht2 y hy (h _ ?_)⟩
  · intro s hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    exact ht1 y (by simpa using hy)
  · exact List.mem_map.2 ⟨y, by simpa using hy, rfl⟩

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ}

theorem measurableSet_cell (hφm : Measurable φ) (w : List (ℚ × Bool)) : MeasurableSet (Cell φ w) := by
  have h : Cell φ w = ⋂ t ∈ w.toFinset, {x | φ x < t.1 ↔ t.2 = true} := by
    ext x; simp [Cell]
  rw [h]
  exact Finset.measurableSet_biInter _ fun t _ => ((measurableSet_lt hφm measurable_const).mem.iff measurable_const).setOf

/-- **A countable Borel coloring.** -/
theorem exists_coloring (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) :
    ∃ c : X → ℕ, Measurable c ∧ ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  let W : ℕ → List (ℚ × Bool) := fun n => (Encodable.decode n).getD []
  let P : X → ℕ → Prop := fun x n => x ∈ Cell φ (W n) ∧ ∀ y, R.r x y → G.Adj x y → y ∉ Cell φ (W n)
  have h1 : ∀ x, ∃ n, P x n := fun x => by
    obtain ⟨w, h2, h3⟩ := exists_cell hφ (hG.finite x)
    refine ⟨Encodable.encode w, ?_⟩
    have h4 : W (Encodable.encode w) = w := by simp only [W, Encodable.encodek, Option.getD_some]
    exact ⟨by rwa [h4], fun y _ hy => by rw [h4]; exact h3 y hy⟩
  refine ⟨fun x => Nat.find (h1 x), measurable_find h1 fun n => ?_, fun x y e h => ?_⟩
  · refine ((measurableSet_cell hφm (W n)).mem.and (R.measurable_forall measurable_id ?_)).setOf
    exact hG.measurable.imp ((measurableSet_cell hφm (W n)).mem.comp measurable_snd).not
  · have h2 := Nat.find_spec (h1 x)
    have h3 := Nat.find_spec (h1 y)
    simp only at h
    rw [← h] at h3
    exact h2.2 y (hG.rel e) e h3.1

/-- The points accepted before the turn of the color `n`. -/
def accepted (G : SimpleGraph X) (c : X → ℕ) : ℕ → Set X
  | 0 => ∅
  | n + 1 => accepted G c n ∪ {x | c x = n ∧ ∀ y, G.Adj x y → y ∉ accepted G c n}

omit [MeasurableSpace X] in
theorem mem_accepted {c : X → ℕ} {n : ℕ} {x : X} : x ∈ accepted G c n ↔ c x < n ∧ ∀ y, G.Adj x y → y ∉ accepted G c (c x) := by
  induction n with
  | zero => simp [accepted]
  | succ n ih =>
    rw [accepted, mem_union, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · exact .inl ⟨h3, h2⟩
      · exact .inr ⟨h3, h3 ▸ h2⟩

/-- **A Borel maximal independent set.** -/
theorem exists_maximal_independent (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) :
    ∃ S, MeasurableSet S ∧ (∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) ∧ ∀ x ∉ S, ∃ y ∈ S, G.Adj x y := by
  obtain ⟨c, hc, h1⟩ := exists_coloring hG hφ hφm
  have hm : ∀ n, MeasurableSet (accepted G c n) := fun n => by
    induction n with
    | zero => exact MeasurableSet.empty
    | succ n ih =>
      have h2 : {x | c x = n ∧ ∀ y, G.Adj x y → y ∉ accepted G c n} =
          {x | c x = n ∧ ∀ y, R.r x y → G.Adj x y → y ∉ accepted G c n} := by
        ext x; exact and_congr_right fun _ => ⟨fun h y _ => h y, fun h y e => h y (hG.rel e) e⟩
      rw [accepted, h2]
      exact ih.union ((hc.eq_const n).and (R.measurable_forall measurable_id
        (hG.measurable.imp (ih.mem.comp measurable_snd).not))).setOf
  refine ⟨⋃ n, accepted G c n, MeasurableSet.iUnion hm, ?_, ?_⟩
  · -- the point with the larger color has no accepted neighbor
    have h2 : ∀ x y, c x < c y → x ∈ ⋃ n, accepted G c n → y ∈ ⋃ n, accepted G c n → ¬G.Adj x y := by
      intro x y h hx hy e
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact (mem_accepted.1 hk).2 x e.symm (mem_accepted.2 ⟨h, (mem_accepted.1 hn).2⟩)
    intro x hx y hy e
    rcases lt_or_gt_of_ne (h1 x y e) with h | h
    · exact h2 x y h hx hy e
    · exact h2 y x h hy hx e.symm
  · intro x hx
    by_contra! h
    refine hx (mem_iUnion.2 ⟨c x + 1, mem_accepted.2 ⟨Nat.lt_succ_self _, fun y e hy => h y (mem_iUnion.2 ⟨_, hy⟩) e⟩⟩)

end Paper10
