import Paper7.ShortData

/-! # Paper 7, §15.4. Net counts for short paths

Take p to be forward traversals minus backward traversals at the head of
an arrow. Write l for the analogous signed count in the last round.
The quantity u is the lesser of p and the forward middle count plus l.
On a positive edge u is at least p minus one. At a vertex the sum of the
input u's minus the sum of the output l's is at most one, even with opposite crossings.
-/

noncomputable section
open Paper7.Threshold Set Classical
namespace Paper7.TreeGame.ShortData
variable {n : ℕ} {f : X n → X n} {short : Prop} (D : ShortData f short)

abbrev p := shortNet D.F D.M D.L
def lastNet (i : Palette n) (y : X n) := D.L i (turn i y) - D.L i y
def u (i : Palette n) (y : X n) := min (D.p i y) (D.M i (turn i y) + D.lastNet i y)

theorem meas_p (i : Palette n) : Measurable (D.p i) := by
  have m := ((D.mf i).add (D.mm i)).add (D.ml i)
  exact (m.comp (continuous_turn i).measurable).sub m

theorem meas_lastNet (i : Palette n) : Measurable (D.lastNet i) :=
  ((D.ml i).comp (continuous_turn i).measurable).sub (D.ml i)

theorem meas_u (i : Palette n) : Measurable (D.u i) :=
  (D.meas_p i).min (((D.mm i).comp (continuous_turn i).measurable).add (D.meas_lastNet i))

theorem start_bound {i : Palette n} {y : X n} (hi : i ∈ (star y).inc) :
    D.F i (turn i y) ≤ 1 := by
  have m : i ∈ (star (turn i y)).activeSet :=
    Finset.mem_union_right _ ((linked' y i).mp hi)
  exact (Finset.single_le_sum (f := fun c => D.F c (turn i y))
    (fun c _ => (D.nonneg c _).1) m).trans (D.first _)

theorem last_bound {i : Palette n} {y : X n} (hi : i ∈ (star y).inc) :
    D.L i (turn i y) ≤ 1 :=
  (Finset.single_le_sum (f := fun c => D.L c (turn c y))
    (fun c _ => (D.nonneg c _).2.2) (Finset.mem_union_left (star y).out hi)).trans (D.last _)

theorem point (i : Palette n) (y : X n) :
    D.p i y ≤ D.F i (turn i y) + D.u i y := by
  have hf := (D.nonneg i (turn i y)).1
  obtain ⟨a,b,c⟩ := D.nonneg i y
  unfold u p shortNet lastNet
  omega

theorem incoming_last (x : X n) : ∑ i ∈ (star x).inc, D.L i (turn i x) ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := (star x).out))
    (fun i _ _ => (D.nonneg i (turn i x)).2.2)).trans (D.last _)

theorem outgoing_first (x : X n) : ∑ i ∈ (star x).out, D.F i x ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁ := (star x).inc))
    (fun i _ _ => (D.nonneg i x).1)).trans (D.first _)

theorem capacity (x : X n) :
    (∑ i ∈ (star x).inc, D.u i x) -
      (∑ i ∈ (star x).out, D.lastNet i (turn i x)) ≤ 1 := by
  have mid := D.middle x
  simp only [Star.activeSet,Finset.sum_union (star x).sep] at mid
  have extra := Finset.sum_nonneg (s := (star x).out)
    (fun i _ => (D.nonneg i (turn i x)).2.1)
  have h := Finset.sum_le_sum (s := (star x).inc)
    (fun i _ => show D.u i x ≤ D.M i (turn i x) + D.lastNet i x from min_le_right _ _)
  simp only [lastNet,invol _ _,Finset.sum_add_distrib,Finset.sum_sub_distrib] at h ⊢
  omega

theorem flow_bound (x : X n) :
    (∑ i ∈ (star x).inc, D.p i x) ≤ ∑ i ∈ (star x).out, D.p i (turn i x) := by
  have h : 0 ≤ div D.p x := by rw [D.divergence];split <;> omega
  exact sub_nonneg.mp h

end Paper7.TreeGame.ShortData
