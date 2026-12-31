import Paper7.PairLaunch

/-!
# Paper 7, §8.1. Regularity of latest visits
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing.Launch

variable {I J X : Type*} {g : I → X ≃ X} (L : Launch g J) [Fintype J]

theorem arrivals_zero (x : X) : L.arrivals 0 x = {L.start} := by
  ext k
  simp [mem_arrivals, eq_comm]

variable [Fintype I]

section Borel

variable [MeasurableSpace X] (hg : ∀ i, Measurable (g i).symm) (hd : BorelChoice L.d)
include hg hd

theorem arrivals_borel (n : ℕ) : BorelChoice (L.arrivals n) := by
  induction n with
  | zero =>
    intro y
    by_cases hy : ({L.start} : Finset J) = y <;> simp [arrivals_zero, hy]
  | succ n ih =>
    rw [arrivals_succ]
    exact (borel_table _ (fun i => (hd.prod ih).pre (hg i))).comp readArrivals

theorem rank_borel : BorelChoice L.rank := by
  intro n
  have ha : ∀ m, MeasurableSet {x | (L.arrivals m x).Nonempty} := by
    intro m
    have e : {x | (L.arrivals m x).Nonempty} =
        ⋃ v : Finset J, ⋃ (_ : v.Nonempty), {x | L.arrivals m x = v} := by
      ext; simp
    rw [e]
    exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => L.arrivals_borel hg hd m v
  have e : {x | L.rank x = n} = {x | (L.arrivals n x).Nonempty} ∩
      ⋂ m, ⋂ (_ : n < m), {x | (L.arrivals m x).Nonempty}ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨(L.latest x).1, fun m h hm => (not_lt_of_ge ((L.latest x).2 m hm)) h⟩
    · rintro ⟨hn, h⟩
      exact le_antisymm (le_of_not_gt fun h' => h _ h' (L.latest x).1) ((L.latest x).2 _ hn)
  rw [e]
  exact (ha _).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (ha m).compl)

theorem slot_borel (n : ℕ) : BorelChoice (L.lastSlot n) := by
  induction n with
  | zero => exact (L.arrivals_borel hg hd 0).comp (fun s => select s L.start)
  | succ n ih =>
    exact ((L.arrivals_borel hg hd (n+1)).prod ih).comp fun p => select p.1 p.2

theorem arrow_borel : BorelChoice L.arrow := by
  refine borel_limit ?_ L.stabilizes
  intro n
  exact (hd.prod (L.slot_borel hg hd n)).comp fun p => (p.1 p.2).1

theorem match_borel [LinearOrder I] (hf : ∀ i, Measurable (g i)) :
    ∃ w : X → Word I, BorelChoice w ∧ Measurable (fun x => eval g (w x) x) ∧
      Function.Involutive (fun x => eval g (w x) x) ∧ ∀ x, eval g (w x) x ≠ x :=
  pairing_borel g hf hg L.arrow (L.arrow_borel hg hd) L.rank L.strictly_increases

end Borel

section Topology

variable [TopologicalSpace X] (hg : ∀ i, Continuous (g i).symm) (hd : IsLocallyConstant L.d)
include hg hd

theorem arrivals_local (n : ℕ) : IsLocallyConstant (L.arrivals n) := by
  induction n with
  | zero =>
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact Eventually.of_forall fun y => by rw [arrivals_zero, arrivals_zero]
  | succ n ih =>
    rw [arrivals_succ]
    exact (local_table _ (fun i => (hd.prodMk ih).comp_continuous (hg i))).comp readArrivals

theorem slot_local (n : ℕ) : IsLocallyConstant (L.lastSlot n) := by
  induction n with
  | zero => exact (L.arrivals_local hg hd 0).comp (fun s => select s L.start)
  | succ n ih =>
    exact ((L.arrivals_local hg hd (n+1)).prodMk ih).comp fun p => select p.1 p.2

theorem guess_local (n : ℕ) : IsLocallyConstant (L.guess n) :=
  (hd.prodMk (L.slot_local hg hd n)).comp fun p => (p.1 p.2).1

theorem match_baire_one [LinearOrder I] (hf : ∀ i, Continuous (g i)) :
    ∃ w : X → Word I, (∃ u : ℕ → X → Word I, (∀ n, IsLocallyConstant (u n)) ∧
        ∀ x, ∀ᶠ n in atTop, u n x = w x) ∧
      Function.Involutive (fun x => eval g (w x) x) ∧ ∀ x, eval g (w x) x ≠ x :=
  pairing_baire_one g hf hg L.arrow L.rank L.strictly_increases L.guess
    (L.guess_local hg hd) L.stabilizes

end Topology

end Paper7.Pairing.Launch

