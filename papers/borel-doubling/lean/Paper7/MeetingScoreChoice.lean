import Paper7.MeetingLevels

/-!
# Paper 7, §15. Choosing a maximal outgoing score

Scores on an edge are read at its head. Break a positive tie by the
least color, and keep the distance rule when all outputs have score zero.
-/

noncomputable section
open Function Set Classical Paper7.Threshold Paper7.Barrier
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame

variable {n : ℕ}

theorem score_choice (p : EdgeField n) (g : X n → Palette n) (hp : ∀ c, Measurable (p c))
    (hg : ∀ c, MeasurableSet {x | g x = c}) (score : Palette n → X n → ℕ)
    (ms : ∀ i, Measurable (score i))
    (pos : ∀ x i, i ∈ (star x).inc → (0 < score i x ↔ 0 < p i x)) :
    ∃ t : X n → Palette n, (∀ c, MeasurableSet {x | t x = c}) ∧
      (∀ x, t x ∈ (star x).out) ∧
      (∀ x, (∃ i, Positive p x i) → Positive p x (t x)) ∧
      (∀ x, (¬∃ i, Positive p x i) → g x ∈ (star x).out → t x = g x) ∧
      ∀ x i, i ∈ (star x).out → score i (turn i x) ≤ score (t x) (turn (t x) x) := by
  obtain ⟨u,mu,ou,_,back⟩ := propagatingChoice p g hp hg
  let a := fun i x => score i (turn i x)
  have ma (i) : Measurable (a i) := (ms i).comp (continuous_turn i).measurable
  have mo (i : Palette n) : MeasurableSet {x : X n | i ∈ (star x).out} :=
    (Set.to_countable {s : Star n | i ∈ s.out}).measurableSet.preimage
      local_star.continuous.measurable
  let P := fun i x => i ∈ (star x).out ∧ (∀ j, j ∉ (star x).out ∨ a j x ≤ a i x) ∧
    (0 < a i x ∨ u x = i)
  have hm (i) : MeasurableSet {x | P i x} := by
    have mh : MeasurableSet {x | ∀ j, j ∉ (star x).out ∨ a j x ≤ a i x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        (mo j).compl.union (measurableSet_le (ma j) (ma i))
    exact (mo i).inter (mh.inter ((measurableSet_lt measurable_const (ma i)).union (mu i)))
  have he (x) : ∃ i, P i x := by
    obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image (star x).out (fun j => a j x) ⟨_,ou x⟩
    by_cases e : 0 < a i x
    · exact ⟨i,hi,fun j => or_iff_not_imp_left.mpr fun h => maxi j (not_not.mp h),.inl e⟩
    refine ⟨u x,ou x,fun j => or_iff_not_imp_left.mpr fun h => ?_,.inr rfl⟩
    exact (maxi j (not_not.mp h)).trans ((le_of_not_gt e).trans (Nat.zero_le _))
  obtain ⟨t,ht,_,mt⟩ := least_available P hm he
  have best (x i) (hi : i ∈ (star x).out) : a i x ≤ a (t x) x :=
    ((ht x).2.1 i).resolve_left (not_not.mpr hi)
  have eq (x i) (hi : i ∈ (star x).out) : 0 < a i x ↔ 0 < p i (turn i x) :=
    pos _ _ ((linked x i).mp hi)
  refine ⟨t,mt,fun x => (ht x).1,?_,?_,best⟩
  · rintro x ⟨i,hi,h⟩
    exact ⟨(ht x).1,(eq x _ (ht x).1).mp (((eq x i hi).mpr h).trans_le (best x i hi))⟩
  · intro x none h
    have ht' := ((ht x).2.2).resolve_left (fun e =>
      none ⟨_,(ht x).1,(eq x _ (ht x).1).mp e⟩)
    exact ht'.symm.trans (back x none h)

variable [NeZero n]

/-- The score field can come from a different routing of the same compression.
Only the prescribed divergence and Borel measurability are required of its flow. -/
theorem scored_propagation (hn : 2 ≤ n) {f : X n → X n} (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ a ∈ S, a • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) (p : EdgeField n) (hp : ∀ i, Measurable (p i))
    (hd : ∀ x, div p x = if x ∈ range f then 0 else 1)
    (score : Palette n → X n → ℕ) (ms : ∀ i, Measurable (score i))
    (pos : ∀ x i, i ∈ (star x).inc → (0 < score i x ↔ 0 < p i x)) :
    ∃ g t : X n → Palette n, Propagation p g t h.dist ∧
      ∀ x i, i ∈ (star x).out → score i (turn i x) ≤ score (t x) (turn (t x) x) := by
  obtain ⟨_,g,_,_,_,mg,missing,near,_⟩ := compression_boundary hn f hf hi S move h
  have nonneg (x) : 0 ≤ div p x := by rw [hd]; split <;> omega
  have closer (x) (e : div p x = 0) : h.dist (turn (g x) x) < h.dist x := by
    apply (near x _).1
    rw [hd] at e
    split at e
    · assumption
    · omega
  have valid (x) (ho : g x ∈ (star x).out) : h.dist (turn (g x) x) < h.dist x :=
    (near x (by by_contra hm; exact (star x).unique (missing x hm) ho)).1
  obtain ⟨t,mt,ot,pt,bt,best⟩ := score_choice p g hp mg score ms pos
  exact ⟨g,t,⟨hp,mt,valid,ot,force_good p h.dist g hp mg nonneg closer,
    propagate p g h.dist nonneg closer valid t ot pt bt⟩,best⟩

end Paper7.TreeGame
