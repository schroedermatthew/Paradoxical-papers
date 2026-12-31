import Paper9.TowerScore

/-! Once the nonzero bases are uniformly rare, attach them
injectively to zero bases. Each nonzero column grows by at
least one and the invariant mass of its representatives does
not increase. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns
variable {d : Columns G X} {N H k : ℕ} {δ η : ℝ}

variable [MeasurableSpace X] {v : Test G X}

structure Tall (v : Test G X) (d : Columns G X) (N H k : ℕ) (δ : ℝ) : Prop where
  height : ∀ x, d.height x ≤ H
  bound : ∀ x, -(N : ℤ) ≤ d.score v.A v.B x ∧ d.score v.A v.B x ≤ N
  small : Small G (side v d (· ≠ 0)) δ
  tall : ∀ x, d.score v.A v.B x ≠ 0 → k ≤ d.height x

variable [CompactSpace X]

lemma merged_tall (z : Tall v d N H k δ)
    (m : d.Merge (side v d (· ≠ 0)) (side v d (· = 0)))
    (x) (hx : x ∈ m.result.base) :
    (-(N : ℤ) ≤ m.result.score v.A v.B x ∧ m.result.score v.A v.B x ≤ N) ∧
    (m.result.score v.A v.B x ≠ 0 → k+1 ≤ m.result.height x ∧
      x ∈ m.slotMap '' side v d (· ≠ 0)) := by
  have e : d.score v.A v.B x = 0 := by
    have y : x ∈ d.base \ side v d (· ≠ 0) := m.base ▸ hx
    by_contra n
    exact y.2 ⟨y.1,n⟩
  have c := m.cap x hx
  unfold side at c
  rw [d.score_qty (A := v.A) (B := v.B) (· = 0),ite_eq_left e] at c
  rw [m.score_eq x hx,e,zero_add]
  by_cases non : (m.parts x).Nonempty
  · obtain ⟨y,hy⟩ := non
    have eq : m.parts x = {y} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hy,fun w hw => Finset.card_le_one.mp c w hw y hy⟩
    rw [eq,Finset.sum_singleton]
    refine ⟨z.bound _,fun h => ⟨?_,?_⟩⟩
    · rw [m.height_eq x hx,eq,Finset.sum_singleton]
      have u := z.tall y h
      have r : 0 < d.height x := positive d.t.tower x
      omega
    have p := m.src x hx y hy
    exact ⟨y,p,((m.slot x hx y hy).trans (show d.b.r (m.slotMap y) = m.slotMap y from
      (m.into p).1)).symm⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp non,Finset.sum_empty]
  simp

variable [Countable G] [BorelSpace X] [ContinuousConstSMul G X] [TotallyDisconnectedSpace X]
    [Nonempty X]

lemma grow (cmp : Strict G X) (z : Tall v d N H k δ) (gap : (H : ℝ) * (δ+δ) < 1) :
    ∃ u : Columns G X, d.T ≤ u.T ∧ Tall v u N (2*H) (k+1) δ := by
  let E := side v d (· ≠ 0)
  let P := side v d (· = 0)
  have c : IsClopen E := side_cl v d _
  have p : IsClopen P := side_cl v d _
  have le (μ : Measure X) (prob : IsProbabilityMeasure μ) (inv : SMulInvariantMeasure G X μ) :
      μ.real E < μ.real P := by
    have s := d.enough (inv_gtower d.t inv) z.height
    have cover : d.base ⊆ E ∪ P := fun x hx => by
      by_cases u : d.score v.A v.B x = 0
      · exact Or.inr ⟨hx,u⟩
      exact Or.inl ⟨hx,u⟩
    by_contra! h
    have r : μ.real E ≤ δ := z.small μ prob inv
    have q := (measureReal_mono (μ := μ) cover).trans
      ((measureReal_union_le _ _).trans (add_le_add r (h.trans r)))
    exact gap.not_ge (s.trans (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)))
  obtain ⟨a⟩ := cmp _ _ c p le
  have safe (x) (hx : x ∈ P) : d.b.r x ∉ E := by
    rw [show d.b.r x = x from hx.1]
    exact fun h => h.2 hx.2
  obtain ⟨m⟩ := d.merge c (fun _ h => h.1) safe a
  refine ⟨m.result,m.le,m.height_le (n := 1) z.height ?_,?_,?_,?_⟩
  · intro x
    unfold P side
    rw [d.score_qty (A := v.A) (B := v.B) (· = 0)]
    split <;> omega
  · intro x
    rw [m.result.score_same (m.result.b.move x)]
    exact (merged_tall z m _ (m.result.root x)).1
  · intro μ hp hi
    have sub : side v m.result (· ≠ 0) ⊆ m.slotMap '' E :=
      fun x h => ((merged_tall z m x h.1).2 h.2).2
    have eq : μ (m.slotMap '' E) = μ E := by
      rw [image_eq_range]
      exact inv_gtower m.result.t hi E c.isOpen.measurableSet _
        (m.cont.measurable.comp measurable_subtypeVal) (fun u v h => Subtype.ext
          (m.inj u.property v.property h)) (fun x => m.moves _ x.property)
    refine (measureReal_mono sub).trans ?_
    rw [measureReal_def,eq]
    exact z.small _ hp hi
  intro x
  rw [m.result.score_same (m.result.b.move x),m.result.height_same (m.result.b.move x)]
  exact fun h => ((merged_tall z m _ (m.result.root x)).2 h).1

end Columns
end Paper9.Tower
