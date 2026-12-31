import Paper7.BinaryCountsBase
import Paper7.Score

/-!
# Paper 7, §15.5. Capacity and return bounds at two inputs

Each nonpositive output carrying a last step is an opposed pair. It
uses one output slot and contributes a first step back into the center.
The counting inequalities thus account for both the slot used by a
middle arrival and the next middle step supplied by its return.
-/

noncomputable section
open Paper7.Threshold Classical
namespace Paper7.TreeGame

variable {f : X 2 → X 2}

namespace ShortData
variable (D : ShortData f False)

def arrival (i : Palette 2) (x : X 2) : Scores.Load :=
  if 0 < D.p i x then
    ⟨(D.L i (turn i x)).toNat,(D.M i (turn i x)).toNat,(D.F i (turn i x)).toNat⟩
  else ⟨0,0,0⟩

theorem arrival_out {x : X 2} {i : Palette 2} (h : 0 < D.p i (turn i x)) :
    D.arrival i (turn i x) =
      ⟨(D.L i x).toNat,(D.M i x).toNat,(D.F i x).toNat⟩ := by
  rw [arrival,ite_eq_left h,invol]

theorem arrival_pos (i : Palette 2) (x : X 2) :
    0 < (D.arrival i x).flow ↔ 0 < D.p i x := by
  obtain ⟨a,b,c⟩ := D.nonneg i x
  unfold arrival Scores.Load.flow
  split
  · simp only
    unfold p shortNet at *
    omega
  · simp_all

theorem binary_score_pos (i : Palette 2) (x : X 2) :
    0 < (D.arrival i x).score ↔ 0 < D.p i x := by
  rw [← D.arrival_pos]
  unfold Scores.Load.score Scores.Load.flow
  split_ifs <;> omega

theorem measurable_binary_score (i : Palette 2) :
    Measurable (fun x => (D.arrival i x).score) := by
  let q (a : ℤ × ℤ × ℤ × ℤ) :=
    if 0 < a.1 then
      (Scores.Load.mk a.2.1.toNat a.2.2.1.toNat a.2.2.2.toNat).score
    else (Scores.Load.mk 0 0 0).score
  have m : Measurable q := Measurable.of_discrete
  have r := (continuous_turn i).measurable
  have eq : (fun x => (D.arrival i x).score) =
      fun x => q (D.p i x,D.L i (turn i x),D.M i (turn i x),D.F i (turn i x)) := by
    funext x
    unfold q arrival
    split <;> rfl
  rw [eq]
  exact m.comp ((D.meas_p i).prodMk (((D.ml i).comp r).prodMk
    (((D.mm i).comp r).prodMk ((D.mf i).comp r))))

def occupied (x : X 2) := (star x).out.filter fun i => 0 < D.p i (turn i x)

end ShortData

namespace Clean
variable {D : ShortData f False} (C : Clean D) {x : X 2} {i j : Palette 2}

theorem pair_sum (hi : i ∈ (star x).inc) (hj : j ∈ (star x).inc) (ne : i ≠ j)
    (v : Palette 2 → ℤ) : ∑ c ∈ (star x).inc, v c = v i + v j := by
  have e : ({i,j} : Finset (Palette 2)) = (star x).inc := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact hi
      · exact hj
    · simp [Star.sizeIn,ne]
  rw [← e,Finset.sum_pair ne]

include C

theorem silent (hi : i ∈ (star x).inc) (hp : 0 < D.p i x) :
    D.M i x = 0 ∧ D.L i x = 0 := by
  obtain ⟨a,b,c⟩ := D.nonneg i x
  unfold ShortData.p shortNet at hp
  by_cases h : 0 < D.F i x + D.M i x + D.L i x
  · have := C.opposed _ _ (.inl hi) h (by omega)
    omega
  · omega

theorem paired (hi : i ∈ (star x).out) (hp : ¬ 0 < D.p i (turn i x)) :
    D.M i x = 0 ∧ D.L i x ≤ 1 ∧ D.L i x ≤ D.F i (turn i x) := by
  obtain ⟨a,b,c⟩ := D.nonneg i x
  have d := (D.nonneg i (turn i x)).1
  unfold ShortData.p shortNet at hp
  rw [invol] at hp
  by_cases h : 0 < D.F i x + D.M i x + D.L i x
  · have := C.opposed _ _ (.inr hi) h (by omega)
    omega
  · omega

theorem returning (noLast : ∀ c ∈ (star x).out, 0 < D.p c (turn c x) → D.L c x = 0) :
    (∑ c ∈ (star x).out, D.L c x) ≤ ∑ c ∈ (star x).out, D.F c (turn c x) := by
  apply Finset.sum_le_sum
  intro c hc
  by_cases h : 0 < D.p c (turn c x)
  · rw [noLast c hc h]
    exact (D.nonneg c _).1
  · exact (C.paired hc h).2.2

theorem slots (noLast : ∀ c ∈ (star x).out, 0 < D.p c (turn c x) → D.L c x = 0) :
    (D.occupied x).card + (∑ c ∈ (star x).out, D.L c x) ≤ (3 : ℤ) := by
  have bound (c) (hc : c ∈ (star x).out) :
      (if 0 < D.p c (turn c x) then (1 : ℤ) else 0) + D.L c x ≤ 1 := by
    split
    · rw [noLast _ hc ‹_›]; omega
    · simpa using (C.paired hc ‹_›).2.1
  have h := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at h
  simpa [ShortData.occupied,Star.sizeOut] using h

theorem middle_bound (b : ℕ) (bound : ∀ c ∈ (star x).out,
    (D.arrival c (turn c x)).middle ≤ b) :
    (∑ c ∈ (star x).out, D.M c x) ≤ ((D.occupied x).card : ℤ) * b := by
  have h (c) (hc : c ∈ (star x).out) :
      D.M c x ≤ if 0 < D.p c (turn c x) then (b : ℤ) else 0 := by
    split
    · have e := bound c hc
      rw [D.arrival_out ‹_›] at e
      simp only at e
      omega
    · exact (C.paired hc ‹_›).1.le
  have e := Finset.sum_le_sum h
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at e
  exact e

end Clean
end Paper7.TreeGame
