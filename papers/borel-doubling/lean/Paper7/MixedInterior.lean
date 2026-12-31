import Paper7.CoveredRealization

/-! # §§12.2–12.3. Simultaneous coverage with any choice of reserved zero children -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame Function Set MeasureTheory
open Paper7.Arrays.Example (Γ)
open scoped Paper7.TreeGame.Port
namespace Paper7.TreeGame.Covered

variable {n : ℕ} {ρ : Reservations}

/-- Every nonempty type has a positive number of internal outputs. -/
theorem parent_step (hn : 2 ≤ n) (P : Scheme n ρ) (x : Ω n ρ) (h : word x ≠ []) :
    ∃ c, P.inner x c ∧ (word (P.go c x)).length < (word x).length := by
  have pos : 0 < up n ρ (word x) := by
    cases e : word x with
    | nil => exact (h e).elim
    | cons b w => exact lt_of_lt_of_le (by omega : 0 < n) (up_low ρ w b)
  obtain ⟨y,hy,hw⟩ := P.link_parent hn x 0 pos
  have a : P.Adj _ x y := .inr hy
  refine ⟨_,.inl ⟨_,a⟩,?_⟩
  rw [P.via a,hw,List.length_tail]
  have := List.length_pos_iff.mpr h
  omega

/-- A single completed interior, rooted at the empty type, for an arbitrary
assignment of n or n+1 to the zero children. The same point works at all depths. -/
theorem mixed (hn : 2 ≤ n) (ρ : Reservations) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x) :
    ∃ (P : Scheme n ρ) (z : Ω n ρ → X n) (x : Ω n ρ),
      Measurable z ∧ (∀ y, star (z y) = P.label y) ∧
      (∀ y c, P.inner y c → z (P.go c y) = turn c (z y)) ∧
      word x = [] ∧ ∀ w : List (Palette n), z (w.foldr P.go x) ∈ range f := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p,hp,neutral,bound,divergence⟩ := terminal_field hn f hf hi S move
  have pos (x) : 0 ≤ div p x := by rw [divergence]; split <;> omega
  have scores (i : Palette n) : ∃ τ : Second ℕ,
      ∀ a, p i (head i a (againstFirst τ a)) ≤ 0 := (neutral i).2
  choose τ gate using scores
  let P : Scheme n ρ := ⟨Port.Cyclic.system n⟩
  obtain ⟨μ,hm,A,stars,internal,mv⟩ := P.realize hn τ
  let L := A.law p gate pos (A.integrable p hp bound)
  obtain ⟨x,hx⟩ := L.full
  have descend (y : Ω n ρ) (ok : L.Safe y) : ∃ x, word x = [] ∧ L.Safe x := by
    induction y using WellFounded.induction (measure (fun y : Ω n ρ => (word y).length)).wf with
    | h y ih =>
      by_cases hy : word y = []
      · exact ⟨y,hy,ok⟩
      obtain ⟨c,_,short⟩ := parent_step hn P y hy
      apply ih _ short
      rw [← mv]
      exact ok.reroot c
  obtain ⟨y,empty,good⟩ := descend x hx
  refine ⟨P,A.pt,y,A.measurable,stars,?_,empty,?_⟩
  · intro v c hc
    rw [← mv]
    exact A.projects v c (by rwa [internal])
  · intro w
    rw [← mv]
    have eq : div p (A.pt (w.foldr A.move y)) = 0 := Int.cast_eq_zero.mp (good w).1
    rw [divergence] at eq
    by_contra e
    simp [e] at eq

end Paper7.TreeGame.Covered
