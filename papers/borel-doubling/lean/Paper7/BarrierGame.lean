import Paper7.Games
import Paper7.ThresholdMedian

/-! # Paper 7 §8.3. The two matching tests on each color

The player at a tail moves first. Determinacy is applied twice, once with
each player trying to put the edge into the matching. The two exceptional
sets need not be complements.
-/

open Paper2.EdgeGame Paper7.Threshold Classical

namespace Paper7.Barrier

variable {n : ℕ}

/-- Extend a specified list of colors within a pool to any intermediate size. -/
theorem extend {C : Type} {A B : Finset C} {k : ℕ} (h : A ⊆ B)
    (hA : A.card ≤ k) (hB : k ≤ B.card) :
    ∃ I : Finset C, A ⊆ I ∧ I ⊆ B ∧ I.card = k := by
  obtain ⟨L,hl,hs⟩ := Finset.exists_subset_card_eq (s := B \ A)
    (show k - A.card ≤ (B \ A).card by have := Finset.le_card_sdiff A B; omega)
  exact ⟨A ∪ L, Finset.subset_union_left, Finset.union_subset h (hl.trans Finset.sdiff_subset),
    by rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hl),hs]; omega⟩

/-- First put A among the a colors. There are still b colors to choose
even if all first choices belonged to the second pool. -/
theorem pools {C : Type} {A U V : Finset C} {a b : ℕ}
    (h : A ⊆ U) (ha : A.card ≤ a) (hu : a ≤ U.card) (hv : a+b ≤ V.card) :
    ∃ I O : Finset C, I.card = a ∧ O.card = b ∧ Disjoint I O ∧
      A ⊆ I ∧ I ⊆ U ∧ O ⊆ V := by
  obtain ⟨I,hA,hI,hi⟩ := extend h ha hu
  obtain ⟨O,hO,ho⟩ := Finset.exists_subset_card_eq (s := V \ I)
    (show b ≤ (V \ I).card by have := Finset.le_card_sdiff I V; omega)
  exact ⟨I,O,hi,ho,Finset.disjoint_sdiff.mono_right hO,hA,hI,hO.trans Finset.sdiff_subset⟩

abbrev Hit (n : ℕ) := Palette n → Play ℕ → Play ℕ → Prop

/-- A tie between the two directed descriptions of the edge is resolved
before the game, so exactly one incident color is selected. -/
def OneHit (p : Hit n) : Prop :=
  ∀ I O : Finset (Palette n), I.card = n → O.card = n+1 → Disjoint I O →
    ∃ v : View (Palette n) ℕ, ∀ u, ∃! c,
      (c ∈ I ∧ p c (branch u c) (center v u c)) ∨
      (c ∈ O ∧ p c (center v u c) (branch u c))

/-- The first player either forces membership or the second forces
nonmembership. Apply to the complement for the other order of objectives. -/
theorem decide_hit (p : Hit n)
    (hp : ∀ c, MeasurableSet {z : Play ℕ × Play ℕ | p c z.1 z.2}) (c : Palette n) :
    (∃ σ : First ℕ, ∀ b, p c (againstSecond σ b) b) ∨
    (∃ τ : Second ℕ, ∀ a, ¬ p c a (againstFirst τ a)) := by
  let score : Score (Palette n) ℕ := fun i a b => if p i a b then 1 else 0
  have h (i) : Measurable (Function.uncurry (score i)) :=
    Measurable.ite (hp i) measurable_const measurable_const
  rcases integer_threshold borelDeterminacy h c 1 with ⟨σ,hσ⟩ | ⟨τ,hτ⟩
  · refine .inl ⟨σ, ?_⟩
    intro b
    by_contra h
    have := hσ b
    simp [score,h] at this
  · refine .inr ⟨τ, ?_⟩
    intro a h
    have := hτ a
    simp [score,h] at this

/-- §8.3. A Borel predicate on the edge games cannot mark exactly one edge
at every center. -/
theorem impossible (hn : 2 ≤ n) (p : Hit n)
    (hp : ∀ c, MeasurableSet {z : Play ℕ × Play ℕ | p c z.1 z.2})
    (one : OneHit p) : False := by
  let T := Finset.univ.filter fun c => ∃ σ : First ℕ, ∀ b, p c (againstSecond σ b) b
  let H := Finset.univ.filter fun c => ∃ τ : Second ℕ, ∀ a, p c a (againstFirst τ a)
  have ht (c) : ∃ σ : First ℕ, ∀ b, c ∈ T → p c (againstSecond σ b) b := by
    by_cases h : c ∈ T
    · obtain ⟨σ,hw⟩ := (Finset.mem_filter.mp h).2
      exact ⟨σ, fun b _ => hw b⟩
    · exact ⟨fun _ _ => 0, fun _ h' => (h h').elim⟩
  have hh (c) : ∃ τ : Second ℕ, ∀ a, c ∈ H → p c a (againstFirst τ a) := by
    by_cases h : c ∈ H
    · obtain ⟨τ,hw⟩ := (Finset.mem_filter.mp h).2
      exact ⟨τ, fun a _ => hw a⟩
    · exact ⟨fun _ _ => 0, fun _ h' => (h h').elim⟩
  have ht1 : T.card ≤ 1 := by
    choose σ hs using ht
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨I,O,hI,hO,hd,hA,_,_⟩ := pools (A := {i,j}) (V := Finset.univ)
      (a := n) (b := n+1) (Finset.subset_univ _)
      (by have := Finset.card_insert_le i ({j} : Finset (Palette n)); simp at this; omega)
      (by simp; omega) (by simp; omega)
    obtain ⟨v,hv⟩ := one I O hI hO hd
    obtain ⟨u,hu⟩ := join_first v σ
    exact (hv u).unique (.inl ⟨hA (by simp), by rw [hu]; exact hs i _ hi⟩)
      (.inl ⟨hA (by simp), by rw [hu]; exact hs j _ hj⟩)
  have hh1 : H.card ≤ 1 := by
    choose τ hs using hh
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨O,I,hO,hI,hd,hA,_,_⟩ := pools (A := {i,j}) (V := Finset.univ)
      (a := n+1) (b := n) (Finset.subset_univ _)
      (by have := Finset.card_insert_le i ({j} : Finset (Palette n)); simp at this; omega)
      (by simp; omega) (by simp; omega)
    obtain ⟨v,hv⟩ := one I O hI hO hd.symm
    obtain ⟨u,hu⟩ := join_second v τ
    exact (hv u).unique (.inr ⟨hA (by simp), by rw [hu]; exact hs i _ hi⟩)
      (.inr ⟨hA (by simp), by rw [hu]; exact hs j _ hj⟩)
  let U := Finset.univ \ (T ∪ H)
  have room : n + (n+1) ≤ U.card := by
    have h := Finset.le_card_sdiff (T ∪ H) Finset.univ
    have h' := Finset.card_union_le T H
    simp only [Finset.card_univ, Fintype.card_fin] at h
    unfold U
    omega
  obtain ⟨I,O,hI,hO,hd,_,hi,ho⟩ := pools (a := n) (b := n+1) (Finset.empty_subset U)
    (by simp) (by omega) room
  obtain ⟨v,hv⟩ := one I O hI hO hd
  have avoidI (c) : ∃ σ : First ℕ, ∀ b, c ∈ I → ¬ p c (againstSecond σ b) b := by
    rcases decide_hit (fun i a b => ¬p i a b) (fun i => (hp i).compl) c with
      ⟨σ,h⟩ | ⟨τ,h⟩
    · exact ⟨σ,fun b _ => h b⟩
    · have hc : c ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ,fun a => not_not.mp (h a)⟩
      exact ⟨fun _ _ => 0,fun _ x => ((Finset.mem_sdiff.mp (hi x)).2 (Finset.mem_union_right T hc)).elim⟩
  have avoidO (c) : ∃ τ : Second ℕ, ∀ a, c ∈ O → ¬ p c a (againstFirst τ a) := by
    rcases decide_hit p hp c with ⟨σ,h⟩ | ⟨τ,h⟩
    · have hc : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,σ,h⟩
      exact ⟨fun _ _ => 0,fun _ x => ((Finset.mem_sdiff.mp (ho x)).2 (Finset.mem_union_left H hc)).elim⟩
    · exact ⟨τ,fun a _ => h a⟩
  choose σ hσ using avoidI
  choose τ hτ using avoidO
  obtain ⟨u,hu,hw⟩ := Games.joinMixed I v σ τ
  obtain ⟨c,hc,_⟩ := hv u
  rcases hc with ⟨hci,h⟩ | ⟨hco,h⟩
  · rw [hu _ hci] at h
    exact hσ _ _ hci h
  · rw [hw c (fun h => Finset.disjoint_left.mp hd h hco)] at h
    exact hτ _ _ hco h

end Paper7.Barrier
