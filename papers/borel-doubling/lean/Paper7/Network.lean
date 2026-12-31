import Paper7.BarrierSection

/-! # Paper 7, §§12.2 and 14.1. Simultaneous completion of internal stars

An internal color exchanges the two center streams. Every other color
uses its own causal response. The index set may identify arbitrarily
many occurrences, including all occurrences of each of two types. -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Classical
namespace Paper7.TreeGame.Network
variable {n : ℕ} [NeZero n] {J : Type} (s : J → Star n) (step : Palette n → J → J)
  (inside : J → Palette n → Prop)

abbrev All (J : Type) (n : ℕ) := Play (J → Palette n → ℕ)
def localRun (u : All J n) (j : J) : Play (Palette n → ℕ) := fun t => u t j
def core (u : All J n) (j : J) (i : Palette n) := center (s j).view (localRun u j) i

def answer (f : J → Palette n → Stream → Stream) (u : All J n) (j : J) (i : Palette n) :=
  if inside j i then core s u (step i j) i else f j i (core s u j i)

def pad (r : ℕ) (p : Fin r → J → Palette n → ℕ) : All J n :=
  fun l => if h : l < r then p ⟨l,h⟩ else 0

theorem solve (f : J → Palette n → Stream → Stream) (hf : ∀ j i, Causal (f j i)) :
    ∃ u : All J n, ∀ j i, branch (localRun u j) i = answer s step inside f u j i := by
  let F := fun r (p : Fin r → J → Palette n → ℕ) j i =>
    answer s step inside f (pad r p) j i r
  obtain ⟨u,hu⟩ := simultaneous F
  refine ⟨u,fun j i => ?_⟩
  funext r
  have h (k : J) (t : ℕ) (ht : t ≤ r) :
      core s (pad r (before u r)) k i t = core s u k i t := by
    apply center_congr
    intro l hl
    unfold localRun
    rw [pad,dite_eq_left (hl.trans_le ht)]
    rfl
  refine (congrFun (congrFun (hu r) j) i).trans ?_
  unfold F answer
  split
  · exact h _ _ le_rfl
  · exact hf j i _ _ _ (h j)

theorem joined
    (edges : ∀ j i, inside j i → inside (step i j) i ∧ step i (step i j) = j ∧
      Opp (s j) i (s (step i j)))
    (f : J → Palette n → Stream → Stream) (hf : ∀ j i, Causal (f j i)) :
    ∃ x : J → X n, (∀ j, star (x j) = s j) ∧
      (∀ j i, inside j i → turn i (x j) = x (step i j)) ∧
      ∀ j i, (s j).has i → ¬inside j i →
        ∃ a, atEnd i ((s j).role i) a (f j i a) = x j := by
  obtain ⟨u,hu⟩ := solve s step inside f hf
  choose x hs hx using fun j => (s j).match_all (localRun u j)
  refine ⟨x,hs,fun j i hi => ?_,fun j i ha he => ?_⟩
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
