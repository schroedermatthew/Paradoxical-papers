import SubexponentialRanks.LocalStage

/-! # §3.2. A Borel budget paying for every entrance -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Marking
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}
    {w : X → ℕ} {L : ℕ → ℕ} {ε : ℕ → ℝ}

def Y (R : X → X → Prop) (w : X → ℕ) (x : X) := ∃ i, x ∈ D R w i

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem bounded_path {z : ℕ → X} (r : Ray R z) (b : ∃ k, ∀ j, w (z j) ≤ k) (j) :
    Y R w (z j) := by
  obtain ⟨k,h⟩ := b
  exact ⟨k,fun i => z (j+i),by simp,fun i => r (j+i),
    fun i => ⟨trivial,(h _).trans (Nat.le_succ _)⟩⟩

theorem borel (G : LocallyFinite R) (m : Measurable w) : Measurable (Y R w) :=
  Measurable.exists fun i => (Branch.measurable_live G MeasurableSet.univ m (i+1)).mem

theorem entrance (G : LocallyFinite R) (m : Measurable w)
    (T : ∀ i, Stage R w i (L i) (ε i)) :
    ∃ g : X → ℕ, Measurable g ∧ (∀ x, 1 ≤ g x) ∧
    (∀ i x, Y R w x → g x ≤ i+1 → x ∈ D R w i) ∧
    ∀ i x y, R x y → Y R w x → x ∉ D R w i → y ∈ D R w i → (T i).H y ≤ g x := by
  let a (x : X) (n : ℕ) := 1 ≤ n ∧ (Y R w x → ∀ i, x ∉ D R w i →
    (i+1 < n ∧ ∀ y, R x y → y ∈ D R w i → (T i).H y ≤ n))
  have ok (x : X) : ∃ n, a x n := by
    by_cases h : Y R w x
    · obtain ⟨k,hk⟩ := h
      have early (i) (hi : x ∉ D R w i) : i < k := by
        by_contra! e
        obtain ⟨z,b,r,p⟩ := hk
        exact hi ⟨z,b,r,fun j => ⟨trivial,(p j).2.trans (Nat.succ_le_succ e)⟩⟩
      have late : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Set.Iio k, ∀ y ∈ {z | R x z}, (T i).H y ≤ n := by
        apply (finite_Iio k).eventually_all.mpr
        intro i _
        apply (G.finite x).eventually_all.mpr
        intro y _
        exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
      obtain ⟨n,l,b⟩ := ((eventually_gt_atTop k).and late).exists
      exact ⟨n,by omega,fun _ i h => ⟨(Nat.succ_le_of_lt (early i h)).trans_lt l,
        fun y e _ => b i (early i h) y e⟩⟩
    exact ⟨1,le_rfl,fun e => (h e).elim⟩
  have md (i) : MeasurableSet (D R w i) := Branch.measurable_live G MeasurableSet.univ m _
  have test (n) : MeasurableSet {x | a x n} :=
    (measurable_const.and ((borel G m).imp (Measurable.forall fun i =>
      (md i).mem.not.imp (measurable_const.and
        (forallNeighbors G (p := fun _ y => y ∈ D R w i → (T i).H y ≤ n)
          (((md i).mem.imp (measurableSet_le (T i).test measurable_const).mem).comp
            measurable_snd)))))).setOf
  refine ⟨fun x => Nat.find (ok x),measurable_find ok test,
    fun x => (Nat.find_spec (ok x)).1,?_,?_⟩
  · intro i x h b
    by_contra n
    exact ((Nat.find_spec (ok x)).2 h i n).1.not_ge b
  · exact fun i x y e h n => ((Nat.find_spec (ok x)).2 h i n).2 y e

end Marking
end SubexponentialRanks
