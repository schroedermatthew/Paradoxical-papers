import RandomFinitePartitions.Round

/-! # §3.2. Uniform rounding on a fixed finite alphabet -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

def Bounded (F : Finset C) (M : ℕ) (w : Report) := w.active ⊆ F ∧ w.den ≤ M

theorem bounded_finite (F : Finset C) (M : ℕ) : {p | Bounded F M p}.Finite := by
  let f (p : Report) (c : ↥F) : Fin (M+1) := ⟨min M (p.count c.val),by omega⟩
  refine Set.finite_univ.of_injOn (f := f) (Set.mapsTo_univ _ _) ?_
  have eq (p : Report) (hp : Bounded F M p) (c : ↥F) : (f p c).val = p.count c.val := by
    apply min_eq_right
    by_cases a : c.val ∈ p.active
    · exact (Finset.single_le_sum (f := p.count) (fun _ _ => Nat.zero_le _) a).trans hp.2
    rw [p.zero a]
    omega
  intro p hp q hq e
  have t : p.count = q.count := by
    funext c
    by_cases a : c ∈ F
    · rw [← eq p hp ⟨c,a⟩,← eq q hq ⟨c,a⟩,e]
    rw [p.zero (fun h => a (hp.1 h)),q.zero (fun h => a (hq.1 h))]
  have a : p.active = q.active := by ext i; rw [p.mem,q.mem,t]
  cases p
  cases q
  congr

theorem select_finite (F : Finset C) {A : Type} [MeasurableSpace A] (u : A → C → ℝ)
    (m : ∀ c, Measurable fun a => u a c) (p : ∀ a c, 0 ≤ u a c) (s : ∀ a, HasSum (u a) 1)
    (off : ∀ x c, c ∉ F → u x c = 0) {δ : ℝ} (d : 0 < δ) (l : δ ≤ 1) :
    ∃ w : A → Report, Measurable w ∧ (range w).Finite ∧ ∀ a, Good (u a) δ (w a) := by
  have : Nonempty Report := by
    let v : C → ℕ := fun c => if c = (0,0) then 1 else 0
    exact ⟨⟨{(0,0)},v,fun c => by simp [v],Finset.singleton_nonempty _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat Report
  obtain ⟨M,hM⟩ := exists_nat_gt ((F.card:ℝ)/(δ/2))
  have hit (a : A) : ∃ n, Good (u a) δ (e n) ∧ Bounded F M (e n) := by
    have low : 1-δ/2 < ∑ c ∈ F, u a c := by
      rw [show ∑ c ∈ F, u a c = (∑' c, u a c) from (tsum_eq_sum (off a)).symm,(s a).tsum_eq]
      linarith
    obtain ⟨w,h⟩ := report_bounded (p a) (s a) d l low hM
    obtain ⟨n,rfl⟩ := he w
    exact ⟨n,h⟩
  have test (w : Report) : MeasurableSet {a | Good (u a) δ w} := by
    have ov : Measurable fun a => overlap w.w (u a) :=
      Measurable.tsum fun c => measurable_const.min (m c)
    exact ((Measurable.forall fun c => (measurable_const (a := c ∈ w.active)).imp
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (m c)).mem).and (measurableSet_le (measurable_const (a := 1-δ)) ov).mem).setOf
  refine ⟨fun a => e (Nat.find (hit a)),(measurable_of_countable e).comp
    (measurable_find hit fun i => (((test (e i)).mem).and measurable_const).setOf),
    (bounded_finite F M).subset ?_,fun a => (Nat.find_spec (hit a)).1⟩
  rintro _ ⟨a,rfl⟩
  exact (Nat.find_spec (hit a)).2

end RandomFinitePartitions.Coupling

