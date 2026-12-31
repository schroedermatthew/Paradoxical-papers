import Paper7.OrchardBase
import Paper7.OrderForest

/-! # Paper 7 §13.2. Boundary plays depending on the interior type

The strategy on a reserved edge may now depend on its color and the
entire finite word at the interior vertex. At each round a countable
measurable partition by that word reduces the proof to finite histories.
-/

noncomputable section
open Paper7.Threshold Paper2.EdgeGame Classical Function Set

namespace Paper7.TreeGame.Network

variable {n : ℕ} [NeZero n] {J W : Type} [MeasurableSpace J] [Countable W]
  (s : J → Star n) (step : Palette n → J → J) (inside : J → Palette n → Prop)
  (key : J → W)

/-- Causal responses at countably many types give measurable plays
without any assumption on the parameter space beyond measurability. -/
theorem rounds_by_type
    (ms : Measurable s) (mt : ∀ i, Measurable (step i))
    (mi : ∀ i, MeasurableSet {j | inside j i})
    (mk : ∀ w, MeasurableSet {j | key j = w})
    (f : W → Palette n → Stream → Stream) (hf : ∀ w i, Causal (f w i))
    (u : All J n) (hu : ∀ j i, branch (localRun u j) i =
      answer s step inside (fun j => f (key j)) u j i) :
    ∀ r, Measurable (u r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    apply Measurable.of_eval
    intro i
    have a : Measurable (fun j => core s u j i r) :=
      finite_history s ms u r ih _ (fun j k h e => core_history s u i r j k h e r le_rfl)
    have b (w : W) : Measurable (fun j => f w i (core s u j i) r) :=
      finite_history s ms u r ih _ (fun j k h e =>
        hf w i _ _ _ (core_history s u i r j k h e))
    have eq : (fun j => u r j i) =
        (fun j => if inside j i then core s u (step i j) i r
          else f (key j) i (core s u j i) r) := by
      funext j
      change branch (localRun u j) i r = _
      rw [hu,answer]
      split <;> rfl
    rw [eq]
    exact (a.comp (mt i)).ite (mi i)
      (Ordering.measurable_switch (a := key) mk (fun w j => f w i (core s u j i) r) b)

/-- Simultaneous completion with an exterior strategy at every type
and color. Rerooting along internal edges preserves this completion. -/
theorem joined_by_type
    (ms : Measurable s) (mt : ∀ i, Measurable (step i))
    (mi : ∀ i, MeasurableSet {j | inside j i})
    (mk : ∀ w, MeasurableSet {j | key j = w})
    (edges : ∀ j i, inside j i → inside (step i j) i ∧ step i (step i j) = j ∧
      Opp (s j) i (s (step i j)))
    (f : W → Palette n → Stream → Stream) (hf : ∀ w i, Causal (f w i)) :
    ∃ x : J → X n, Measurable x ∧ (∀ j, star (x j) = s j) ∧
      (∀ j i, inside j i → turn i (x j) = x (step i j)) ∧
      ∀ j i, (s j).has i → ¬inside j i →
        ∃ a, atEnd i ((s j).role i) a (f (key j) i a) = x j := by
  obtain ⟨u,hu⟩ := solve s step inside (fun j => f (key j)) (fun j => hf (key j))
  have mu := rounds_by_type s step inside key ms mt mi mk f hf u hu
  choose x hs hx using fun j => (s j).match_all (localRun u j)
  refine ⟨x,measurable_completion s ms u mu x hx,hs,fun j i hi => ?_,fun j i ha he => ?_⟩
  · obtain ⟨hr,he,ho⟩ := edges j i hi
    have h₁ := hx j i (ho.elim (fun h => .inr h.1) (fun h => .inl h.1))
    have h₂ := hx (step i j) i (ho.elim (fun h => .inl h.2) (fun h => .inr h.2))
    have flip : (s (step i j)).role i = !((s j).role i) := by
      rcases ho with ⟨a,b⟩|⟨a,b⟩
      · simp [Star.role,b,show i ∉ (s j).inc from fun h => (s j).unique h a]
      · simp [Star.role,a,show i ∉ (s (step i j)).inc from fun h => (s _).unique h b]
    rw [hu,answer,ite_eq_left hi] at h₁
    rw [hu,answer,ite_eq_left hr,he,flip] at h₂
    rw [← h₁,← h₂]
    exact (atEnd_flip _ _ _ _).symm
  · have h := hx j i ha
    rw [hu,answer,ite_eq_right he] at h
    exact ⟨core s u j i,h⟩

end Paper7.TreeGame.Network
