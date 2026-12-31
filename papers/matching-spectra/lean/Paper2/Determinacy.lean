import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Polish
import Paper2.Games
import Paper2.Bits

/-! Appendix A.3. Reduction of edge-game thresholds to ordinary alternating
Borel games. Martin.lean proves the proposition about Baire space used below. -/

namespace Paper2.EdgeGame

/-- A strategy reads the entire finite history in chronological order. -/
abbrev HistoryStrategy := List ℕ → ℕ

def Follows (i : ℕ) (σ : HistoryStrategy) (u : Play ℕ) : Prop :=
  ∀ r, u (2*r+i) = σ (List.ofFn (before u (2*r+i)))

/-- The usual Borel determinacy statement for alternating natural-number
plays. Player zero chooses the even-indexed moves and wins on A. -/
def BorelDeterminacy : Prop :=
  ∀ A : Set (Play ℕ), MeasurableSet A →
    (∃ σ : HistoryStrategy, ∀ u, Follows 0 σ u → u ∈ A) ∨
    (∃ τ : HistoryStrategy, ∀ u, Follows 1 τ u → u ∉ A)

/-- Resolve the two streams of moves in an ordinary play. -/
def splitPlay (u : Play ℕ) : Play ℕ × Play ℕ :=
  (fun r => u (2*r), fun r => u (2*r+1))

def interleave (a b : Play ℕ) : Play ℕ :=
  fun n => if n % 2 = 0 then a (n/2) else b (n/2)

theorem interleave_even (a b : Play ℕ) (r : ℕ) :
    interleave a b (2*r) = a r := by
  unfold interleave
  rw [ite_eq_left (show 2*r % 2 = 0 by omega), show 2*r/2 = r by omega]

theorem interleave_odd (a b : Play ℕ) (r : ℕ) :
    interleave a b (2*r+1) = b r := by
  unfold interleave
  rw [ite_eq_right (show (2*r+1) % 2 ≠ 0 by omega), show (2*r+1)/2 = r by omega]

@[simp] theorem split_interleave (a b : Play ℕ) :
    splitPlay (interleave a b) = (a,b) :=
  Prod.ext (funext (interleave_even a b)) (funext (interleave_odd a b))

@[simp] theorem interleave_split (u : Play ℕ) :
    interleave (splitPlay u).1 (splitPlay u).2 = u := by
  funext n
  simp only [interleave, splitPlay]
  split <;> congr 1 <;> omega

theorem measurable_splitPlay : Measurable splitPlay :=
  Measurable.prodMk (measurable_pi_iff.mpr fun r => measurable_pi_apply (2*r))
    (measurable_pi_iff.mpr fun r => measurable_pi_apply (2*r+1))

theorem measurable_interleave : Measurable (Function.uncurry interleave) := by
  apply measurable_pi_iff.mpr
  intro n
  change Measurable (fun p : Play ℕ × Play ℕ =>
    if n % 2 = 0 then p.1 (n/2) else p.2 (n/2))
  by_cases h : n % 2 = 0
  · simp only [ite_eq_left h]
    exact (measurable_pi_apply (n/2)).comp measurable_fst
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply (n/2)).comp measurable_snd

/-- Recover the player's own earlier moves recursively from the opponent's
available prefix. At turn 2r+i its length is r for i=0 and r+1 for i=1. -/
def replay (i : ℕ) (σ : HistoryStrategy) (r : ℕ) (u : Fin (r+i) → ℕ) : ℕ :=
  σ (List.ofFn fun j : Fin (2*r+i) =>
    if h : j.val % 2 = i then
      replay i σ (j.val/2) (fun l => u ⟨l.val, by omega⟩)
    else u ⟨j.val/2, by omega⟩)
termination_by r
decreasing_by omega

def firstOfHistory (σ : HistoryStrategy) : First ℕ := replay 0 σ
def secondOfHistory (τ : HistoryStrategy) : Second ℕ := replay 1 τ

theorem follows_first (σ : HistoryStrategy) (b : Play ℕ) :
    Follows 0 σ (interleave (againstSecond (firstOfHistory σ) b) b) := by
  intro r
  rw [Nat.add_zero, interleave_even]
  change replay 0 σ r (before b r) = _
  rw [replay]
  refine congrArg σ (congrArg List.ofFn (funext fun j => ?_))
  by_cases h : j.val % 2 = 0
  · rw [dite_eq_left h]
    unfold before interleave
    rw [ite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    unfold before interleave
    rw [ite_eq_right h]

theorem follows_second (τ : HistoryStrategy) (a : Play ℕ) :
    Follows 1 τ (interleave a (againstFirst (secondOfHistory τ) a)) := by
  intro r
  rw [interleave_odd]
  change replay 1 τ r (before a (r+1)) = _
  rw [replay]
  refine congrArg τ (congrArg List.ofFn (funext fun j => ?_))
  by_cases h : j.val % 2 = 1
  · rw [dite_eq_left h]
    unfold before interleave
    rw [ite_eq_right (show j.val % 2 ≠ 0 by omega)]
    rfl
  · rw [dite_eq_right h]
    unfold before interleave
    rw [ite_eq_left (show j.val % 2 = 0 by omega)]


variable {K : Type*} {s : Score K ℕ} {k : ℕ}

/-- A section of a score at an edge gives a Borel payoff on Baire space. -/
theorem measurable_threshold (hs : ∀ e, Measurable (Function.uncurry (s e)))
    (e : K) (z : ℤ) :
    MeasurableSet {u | z ≤ Function.uncurry (s e) (splitPlay u)} :=
  measurableSet_le measurable_const ((hs e).comp measurable_splitPlay)

/-- Determinacy at an arbitrary integer threshold. A win for the second
player gives the predecessor bound because the score is integer-valued. -/
theorem integer_threshold (hd : BorelDeterminacy)
    (hs : ∀ e, Measurable (Function.uncurry (s e))) (e : K) (z : ℤ) :
    Lower s e z ∨ Upper s e (z - 1) := by
  rcases hd _ (measurable_threshold hs e z) with ⟨σ,hσ⟩ | ⟨τ,hτ⟩
  · refine Or.inl ⟨firstOfHistory σ, fun b => ?_⟩
    simpa only [Set.mem_ofPred_eq, split_interleave, Function.uncurry] using
      hσ _ (follows_first σ b)
  · refine Or.inr ⟨secondOfHistory τ, fun a => ?_⟩
    have h := hτ _ (follows_second τ a)
    simp only [Set.mem_ofPred_eq, split_interleave, Function.uncurry] at h
    omega

theorem borel_threshold (hd : BorelDeterminacy)
    (hs : ∀ e, Measurable (Function.uncurry (s e))) (e : K) (m : ℕ) :
    Lower s e (m+1) ∨ Upper s e m := by
  simpa using integer_threshold hd hs e ((m : ℤ)+1)

/-- The aperiodic bit strategies bound the value. Ordinary Borel
determinacy supplies every intermediate threshold in Conditions. -/
theorem BitControl.borel_conditions (h : BitControl s k) (hd : BorelDeterminacy)
    (hs : ∀ e, Measurable (Function.uncurry (s e))) : Conditions s k :=
  h.conditions fun e m _ => borel_threshold hd hs e m


/-- A total code for a nonempty family of legal moves. The two designated
choices allow a player to prescribe a constant bit across a whole layer. -/
structure RoundCode (A : Type*) (bit : Bool → A) where
  decode : ℕ → A
  surj : Function.Surjective decode
  reserved : ∀ b : Bool, decode b.toNat = bit b

namespace RoundCode

variable {A : Type*} {bit : Bool → A}

noncomputable def ofCountable (bit : Bool → A) [Countable A] : RoundCode A bit := by
  letI : Nonempty A := ⟨bit false⟩
  let f := (exists_surjective_nat A).choose
  have hf : Function.Surjective f := (exists_surjective_nat A).choose_spec
  refine ⟨(fun | 0 => bit false | 1 => bit true | n+2 => f n), ?_, ?_⟩
  · intro a
    obtain ⟨n,rfl⟩ := hf a
    exact ⟨n+2,rfl⟩
  · intro b
    cases b <;> rfl

variable (c : RoundCode A bit)

noncomputable def encode (a : A) := (c.surj a).choose

@[simp] theorem decode_encode (a : A) : c.decode (c.encode a) = a := (c.surj a).choose_spec

theorem measurable_decode [MeasurableSpace A] : Measurable c.decode :=
  measurable_of_countable _

/-- Even if the legal move type varies with the past, any observation
of the decoded move in a fixed measurable space is measurable. -/
theorem measurable_round {Y : Type*} [MeasurableSpace Y]
    (r : ℕ) (g : (Fin r → ℕ) → ℕ → Y) :
    Measurable (fun u : Play ℕ => g (before u r) (u r)) := by
  have hp : Measurable (fun u : Play ℕ => before u r) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  exact (measurable_of_countable (Function.uncurry g)).comp
    (hp.prodMk (measurable_pi_apply r))

/-- Every history-dependent choice of legal moves can be realized by
a stream of natural-number codes. -/
theorem realize {B : (r : ℕ) → (Fin r → ℕ) → Type*}
    {bits : ∀ r h, Bool → B r h} (codes : ∀ r h, RoundCode (B r h) (bits r h))
    (want : ∀ r h, B r h) :
    ∃ u : Play ℕ, ∀ r, (codes r (before u r)).decode (u r) = want r (before u r) := by
  let F := fun (r : ℕ) (t : Fin r → Unit → ℕ) (_ : Unit) =>
    (codes r (fun i => t i ())).encode (want r (fun i => t i ()))
  obtain ⟨u,hu⟩ := simultaneous F
  let v : Play ℕ := fun r => u r ()
  refine ⟨v, fun r => ?_⟩
  have he : v r = (codes r (before v r)).encode (want r (before v r)) :=
    congrFun (hu r) ()
  rw [he, decode_encode]

end RoundCode

/-- Reserved bit codes can be played without observing the other half. -/
theorem BitControl.of_reserved
    (left : ∀ e (b : ℕ → Bool) v,
      s e (fun r => (b r).toNat) v < 0 → EventuallyPeriodic b)
    (right : ∀ e (b : ℕ → Bool) u,
      k < s e u (fun r => (b r).toNat) → EventuallyPeriodic b) :
    BitControl s k where
  left e b := ⟨fun r _ => (b r).toNat, left e b⟩
  right e b := ⟨fun r _ => (b r).toNat, right e b⟩

end Paper2.EdgeGame
