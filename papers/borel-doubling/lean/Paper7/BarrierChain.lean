import Paper7.Boundary

/-! # Paper 7 §12.1. Simultaneous play along a prescribed infinite path

The path edges take their exterior streams from neighboring centers.
Each coordinate still needs only earlier rounds.
-/

noncomputable section

open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Classical

namespace Paper7.TreeGame

variable {n : ℕ}

private theorem include_colors (A B : Finset (Palette n)) (ha : A.card ≤ n)
    (hb : B.card ≤ n+1) (hd : Disjoint A B) : ∃ s : Star n, A ⊆ s.inc ∧ B ⊆ s.out := by
  have sub : A ⊆ Finset.univ \ B := fun i hi => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun e => Finset.disjoint_left.mp hd hi e⟩
  have room := Finset.le_card_sdiff B Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at room
  obtain ⟨I,hI,ex,sz⟩ := Barrier.extend sub ha (by omega)
  have dis : Disjoint I B := (Finset.disjoint_sdiff.mono_right ex).symm
  have sub' : B ⊆ Finset.univ \ I := fun i hi => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun e => Finset.disjoint_left.mp dis e hi⟩
  have room' := Finset.le_card_sdiff I Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at room'
  obtain ⟨O,hO,eo,so⟩ := Barrier.extend sub' hb (by omega)
  exact ⟨⟨I,O,sz,so,Finset.disjoint_sdiff.mono_right eo⟩,hI,hO⟩

structure Chain (n : ℕ) (c : Palette n) (b : Bool) where
  s : ℕ → Star n
  back : ℕ → Palette n
  incoming : ∀ j, back j ∈ (s j).inc
  outgoing : ∀ j, back (j+1) ∈ (s j).out
  diff : ∀ j, back j ≠ c
  side : ∀ j, (s j).has c
  role : ∀ j, (s j).role c = b

theorem chain_exists (hn : 2 ≤ n) (c : Palette n) (b : Bool) : Nonempty (Chain n c b) := by
  let V := Finset.univ \ ({c} : Finset (Palette n))
  have room : 2 ≤ V.card := by
    have h := Finset.le_card_sdiff ({c} : Finset (Palette n)) Finset.univ
    simp only [Finset.card_singleton,Finset.card_univ,Fintype.card_fin] at h
    unfold V
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp room
  let back := fun j : ℕ => if j%2=0 then u else v
  have diff (j) : back j ≠ c := by
    have h : back j ∈ V := by unfold back; split <;> assumption
    simpa using (Finset.mem_sdiff.mp h).2
  have sep (j) : back j ≠ back (j+1) := by
    unfold back
    split_ifs <;> first | exact ne | exact ne.symm | omega
  have ex (j) : ∃ s : Star n, back j ∈ s.inc ∧ back (j+1) ∈ s.out ∧
      s.has c ∧ s.role c = b := by
    cases b
    · obtain ⟨s,hI,hO⟩ := include_colors {back j} {back (j+1),c}
        (by simp; omega) (by simp [diff]; omega) (by simp [sep,diff])
      have hc : c ∈ s.out := hO (by simp)
      exact ⟨s,hI (by simp),hO (by simp),.inr hc,decide_eq_false fun h => s.unique h hc⟩
    · obtain ⟨s,hI,hO⟩ := include_colors {back j,c} {back (j+1)}
        (by simp [diff]; omega) (by simp) (by simp [diff,Ne.symm (sep j)])
      have hc : c ∈ s.inc := hI (by simp)
      exact ⟨s,hI (by simp),hO (by simp),.inl hc,decide_eq_true hc⟩
  choose s hi ho hs hr using ex
  exact ⟨⟨s,back,hi,ho,diff,hs,hr⟩⟩

namespace Chain
variable [NeZero n] {c : Palette n} {b : Bool} (A : Chain n c b)

omit [NeZero n] in
theorem back_role (j : ℕ) : (A.s j).role (A.back j) = true :=
  decide_eq_true (A.incoming j)

omit [NeZero n] in
theorem front_role (j : ℕ) : (A.s j).role (A.back (j+1)) = false :=
  decide_eq_false fun h => (A.s j).unique h (A.outgoing j)

abbrev All (n : ℕ) := Play (ℕ → Palette n → ℕ)

def localRun (u : All n) (j : ℕ) : Play (Palette n → ℕ) := fun t => u t j

def core (u : All n) (j : ℕ) (i : Palette n) := center (A.s j).view (localRun u j) i

def answer (f : ℕ → Palette n → Stream → Stream) (u : All n) (j : ℕ) (i : Palette n) :=
  if i = A.back (j+1) then A.core u (j+1) i
  else if i = A.back j then A.core u (j-1) i
  else f j i (A.core u j i)

def pad (r : ℕ) (p : Fin r → ℕ → Palette n → ℕ) : All n :=
  fun l => if h : l < r then p ⟨l,h⟩ else 0

theorem solve (f : ℕ → Palette n → Stream → Stream) (hf : ∀ j i, Causal (f j i)) :
    ∃ u : All n, ∀ j i, branch (localRun u j) i = A.answer f u j i := by
  let F := fun r (p : Fin r → ℕ → Palette n → ℕ) j i =>
    A.answer f (pad r p) j i r
  obtain ⟨u,hu⟩ := simultaneous F
  refine ⟨u,fun j i => ?_⟩
  funext r
  have h (k t : ℕ) (ht : t ≤ r) :
      A.core (pad r (before u r)) k i t = A.core u k i t := by
    apply center_congr
    intro l hl
    unfold localRun
    rw [pad,dite_eq_left (hl.trans_le ht)]
    rfl
  refine (congrFun (congrFun (hu r) j) i).trans ?_
  unfold F answer
  split_ifs
  · exact h _ _ le_rfl
  · exact h _ _ le_rfl
  · exact hf j i _ _ _ (h j)

theorem joined (f : ℕ → Palette n → Stream → Stream) (hf : ∀ j i, Causal (f j i)) :
    ∃ x : ℕ → X n, (∀ j, star (x j) = A.s j) ∧
      (∀ j, turn (A.back (j+1)) (x j) = x (j+1)) ∧
      ∀ j i, (A.s j).has i → i ≠ A.back j → i ≠ A.back (j+1) →
        ∃ a, atEnd i ((A.s j).role i) a (f j i a) = x j := by
  obtain ⟨u,hu⟩ := A.solve f hf
  choose x hs hx using fun j => (A.s j).match_all (localRun u j)
  refine ⟨x,hs,fun j => ?_,fun j i ha hi ho => ?_⟩
  · have h₁ := hx j _ (.inr (A.outgoing j))
    have h₂ := hx (j+1) _ (.inl (A.incoming (j+1)))
    have ne : A.back (j+1) ≠ A.back (j+1+1) := fun e =>
      (A.s (j+1)).unique (e ▸ A.incoming (j+1)) (A.outgoing (j+1))
    rw [A.front_role,hu,answer,ite_eq_left rfl] at h₁
    rw [A.back_role,hu,answer,ite_eq_right ne,ite_eq_left rfl,Nat.add_sub_cancel] at h₂
    rw [← h₁,← h₂]
    exact (atEnd_flip _ false _ _).symm
  · have h := hx j i ha
    rw [hu,answer,ite_eq_right ho,ite_eq_right hi] at h
    exact ⟨A.core u j i,h⟩

end Chain
end Paper7.TreeGame
