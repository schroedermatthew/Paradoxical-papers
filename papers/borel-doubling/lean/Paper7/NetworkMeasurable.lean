import Paper7.Network

/-! # Paper 7 §12.2. Measurable simultaneous completion

At round r the star and the preceding r rounds form a countable record.
The center's move through r is determined by this record. Causality
therefore makes every exterior reply measurable without any regularity
hypothesis on strategies. The parameter space J need not be countable.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Classical Function Set

namespace Paper7.TreeGame.Network

variable {n : ℕ} {J : Type} [MeasurableSpace J] (s : J → Star n)
  (step : Palette n → J → J) (inside : J → Palette n → Prop)

/-- Any function determined by a star and a finite history is measurable
if these data are measurable. -/
theorem finite_history (ms : Measurable s) (u : All J n) (r : ℕ)
    (prev : ∀ k < r, Measurable (u k)) (g : J → ℕ)
    (determined : ∀ j k, s j = s k → (∀ t < r, u t j = u t k) → g j = g k) :
    Measurable g := by
  let a (j : J) : Star n × (Fin r → Palette n → ℕ) :=
    (s j,fun t => u t.val j)
  have ma : Measurable a := ms.prodMk (Measurable.of_eval fun t => prev t.val t.isLt)
  intro T _
  have eq : g ⁻¹' T = a ⁻¹' (a '' (g ⁻¹' T)) := by
    ext j
    constructor
    · exact fun h => ⟨j,h,rfl⟩
    · rintro ⟨k,hk,he⟩
      have e : g k = g j := determined k j (congrArg Prod.fst he)
        (fun t ht => congrFun (congrArg Prod.snd he) ⟨t,ht⟩)
      rw [mem_preimage,← e]
      exact hk
  rw [eq]
  exact ma (Set.to_countable _).measurableSet

variable [NeZero n]

omit [MeasurableSpace J] in
theorem core_history (u : All J n) (i : Palette n) (r : ℕ) (j k : J)
    (hs : s j = s k) (hp : ∀ t < r, u t j = u t k) :
    ∀ t ≤ r, core s u j i t = core s u k i t := by
  intro t ht
  unfold core
  rw [hs]
  exact center_congr _ _ _ _ _ (fun m hm => hp m (hm.trans_le ht))

/-- The simultaneous solution has measurable coordinates, by strong
induction on the round number. -/
theorem measurable_rounds
    (ms : Measurable s) (mt : ∀ i, Measurable (step i))
    (mi : ∀ i, MeasurableSet {j | inside j i})
    (f : Palette n → Stream → Stream) (hf : ∀ i, Causal (f i))
    (u : All J n) (hu : ∀ j i, branch (localRun u j) i =
      answer s step inside (fun _ => f) u j i) :
    ∀ r, Measurable (u r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    apply Measurable.of_eval
    intro i
    have a : Measurable (fun j => core s u j i r) :=
      finite_history s ms u r ih _ (fun j k h e => core_history s u i r j k h e r le_rfl)
    have b : Measurable (fun j => f i (core s u j i) r) :=
      finite_history s ms u r ih _ (fun j k h e =>
        hf i _ _ _ (core_history s u i r j k h e))
    have eq : (fun j => u r j i) =
        (fun j => if inside j i then core s u (step i j) i r else f i (core s u j i) r) := by
      funext j
      change branch (localRun u j) i r = _
      rw [hu,answer]
      split <;> rfl
    rw [eq]
    exact (a.comp (mt i)).ite (mi i) b

omit [NeZero n] in
theorem measurable_branches (u : All J n)
    (mu : ∀ r, Measurable (u r)) (i : Palette n) :
    Measurable (fun j => branch (localRun u j) i) := by
  apply Measurable.of_eval
  intro r
  exact (measurable_pi_apply i).comp (mu r)

theorem measurable_core (ms : Measurable s) (u : All J n)
    (mu : ∀ r, Measurable (u r)) (i : Palette n) :
    Measurable (fun j => core s u j i) := by
  apply Measurable.of_eval
  intro r
  exact finite_history s ms u r (fun k _ => mu k) _
    (fun j k h e => core_history s u i r j k h e r le_rfl)

theorem measure_pair (i : Palette n) (a b : J → Stream) (ma : Measurable a)
    (mb : Measurable b) : Measurable (fun j => turn i (head i (a j) (b j))) := by
  have h : Measurable (fun j => head i (a j) (b j)) := by
    change Measurable (uncurry (head i) ∘ fun j => (a j,b j))
    exact (measurable_head i).comp (ma.prodMk mb)
  exact (continuous_turn i).measurable.comp h

omit [NeZero n] in
theorem measure_out {Y : Type} [MeasurableSpace Y]
    (ms : Measurable s) (x : J → Y) (y : Palette n → J → Y)
    (my : ∀ i, Measurable (y i))
    (he : ∀ j i, i ∈ (s j).out → y i j = x j) : Measurable x := by
  intro T hT
  have eq : x ⁻¹' T = ⋃ i, {j | i ∈ (s j).out} ∩ (y i ⁻¹' T) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (s j).out.card by rw [Star.sizeOut]; omega)
      exact mem_iUnion.mpr ⟨i,hi,by rw [mem_preimage,he j i hi]; exact hj⟩
    · intro hj
      obtain ⟨i,hi,hy⟩ := mem_iUnion.mp hj
      rw [mem_preimage,← he j i hi]
      exact hy
  rw [eq]
  exact MeasurableSet.iUnion fun i =>
    ((Set.to_countable {t : Star n | i ∈ t.out}).measurableSet.preimage ms).inter (my i hT)

/-- Read the root from any outgoing game. For each possible star the
chosen color is fixed, so this uses only a finite measurable partition. -/
theorem measurable_completion (ms : Measurable s) (u : All J n)
    (mu : ∀ r, Measurable (u r)) (x : J → X n)
    (hx : ∀ j i, (s j).has i →
      atEnd i ((s j).role i) (core s u j i) (branch (localRun u j) i) = x j) :
    Measurable x := by
  have mc := measurable_core s ms u mu
  have mb := measurable_branches u mu
  let y (i : Palette n) (j : J) := turn i (head i (core s u j i) (branch (localRun u j) i))
  apply measure_out s ms x y (fun i => measure_pair i _ _ (mc i) (mb i))
  intro j i hi
  have hr : (s j).role i = false := decide_eq_false (fun h => (s j).unique h hi)
  have h := hx j i (.inr hi)
  rw [hr] at h
  exact h

/-- Simultaneous joining over a measurable family of interior stars. -/
theorem joined_measurable
    (ms : Measurable s) (mt : ∀ i, Measurable (step i))
    (mi : ∀ i, MeasurableSet {j | inside j i})
    (edges : ∀ j i, inside j i → inside (step i j) i ∧ step i (step i j) = j ∧
      Opp (s j) i (s (step i j)))
    (f : Palette n → Stream → Stream) (hf : ∀ i, Causal (f i)) :
    ∃ x : J → X n, Measurable x ∧ (∀ j, star (x j) = s j) ∧
      (∀ j i, inside j i → turn i (x j) = x (step i j)) ∧
      ∀ j i, (s j).has i → ¬inside j i →
        ∃ a, atEnd i ((s j).role i) a (f i a) = x j := by
  obtain ⟨u,hu⟩ := solve s step inside (fun _ => f) (fun _ => hf)
  have mu := measurable_rounds s step inside ms mt mi f hf u hu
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
