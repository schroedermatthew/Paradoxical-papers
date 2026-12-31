import Paper5.ReductionLocal

/-! # Short routes after simultaneous insertions (§14.4)

Each insertion changes values and hole membership only in a fixed ball.
Near one center we use the short path in the single repaired flow.
Far from the centers we keep the old route. In either case the whole
path is in the region of agreement.
-/

namespace Paper5.Reduction
open Classical Cayley

variable {G : Type} [Group G] {S : Finset G} {P Q : Set G} {f g : G → G → ℤ}
  {C : ℤ} {m n p t q : ℕ}

def Agrees (P Q : Set G) (f g : G → G → ℤ) (x : G) : Prop :=
  (x ∈ P ↔ x ∈ Q) ∧ f x = g x

omit [Group G] in
theorem Agrees.trans {R : Set G} {h : G → G → ℤ} {x : G} (a : Agrees P Q f g x)
    (b : Agrees Q R g h x) : Agrees P R f h x :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

omit [Group G] in
theorem Agrees.symm {x : G} (a : Agrees P Q f g x) : Agrees Q P g f x :=
  ⟨a.1.symm,a.2.symm⟩

theorem keep_path (D : Distance S) {v w : G} (h : Reach (FreeStep S C P f) n v w)
    (same : ∀ x, D.d v x ≤ n → Agrees P Q f g x) :
    Reach (FreeStep S C Q g) n v w := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih =>
    have prev (x) (hx : D.d v x ≤ n) := same x (Nat.le_succ_of_le hx)
    rcases h with h|⟨u,h,a,b,s,hs,rfl,lt⟩
    · exact .inl (ih h prev)
    have near : D.d v u ≤ n := by
      apply reach_close D (h.map ?_)
      rintro x y ⟨_,_,j,hj,e,_⟩
      exact ⟨j,hj,e⟩
    obtain ⟨eq,k⟩ := prev _ near
    have out := same _ ((D.triangle _ u _).trans (Nat.add_le_add near (D.step u s hs)))
    exact (ih h prev).next ⟨mt eq.mpr a,mt out.1.mpr b,s,hs,rfl,by rwa [← k]⟩

/-- Quantitative form of the last routing argument in §14.4. -/
theorem simultaneous_short (D : Distance S) (holes : Holes S P m) (old : Short S C P f m p)
    {ρ : ℕ} (N : Set G) (U : G → Set G) (h : G → G → G → ℤ)
    (sep : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → 2*ρ + p*(t+1) + q + 2*(t+1) < D.d i j)
    (locality : ∀ i ∈ N, ∀ x, ρ < D.d i x → Agrees P (U i) f (h i) x)
    (outside : ∀ x, (∀ i ∈ N, ρ < D.d i x) → Agrees P Q f g x)
    (inside : ∀ i ∈ N, ∀ x, D.d i x ≤ ρ → Agrees (U i) Q (h i) g x)
    (routes : ∀ i ∈ N, ∀ x ∉ U i, ∀ y ∉ U i,
      D.d i x ≤ ρ + p*(t+1) + (t+1) → Reach (Edge S) (t+1) x y →
      Reach (FreeStep S C (U i) (h i)) q x y) :
    Short S C Q g t (max (p*(t+1)) q) := by
  intro x hx y hy xy
  have dist := reach_close D xy
  by_cases some : ∃ i ∈ N, D.d i x ≤ ρ + p*(t+1) + (t+1)
  · obtain ⟨i,hi,close⟩ := some
    have agree (z) (hz : D.d x z ≤ q + (t+1)) : Agrees (U i) Q (h i) g z := by
      by_cases inB : D.d i z ≤ ρ
      · exact inside i hi _ inB
      refine (locality i hi z (lt_of_not_ge inB)).symm.trans (outside z ?_)
      intro j hj
      by_cases e : i = j
      · subst j; omega
      have l := sep i hi j hj e
      have l' := D.triangle i x z
      have l'' := D.triangle i z j
      rw [D.symm z j] at l''
      omega
    have a := mt (agree x (by rw [D.self]; omega)).1.mp hx
    have b := mt (agree y (by omega)).1.mp hy
    have r := routes i hi x a y b close xy
    exact (keep_path D r (fun z hz => agree z (by omega))).mono (le_max_right _ _)
  · have agree (z) (hz : D.d x z ≤ p*(t+1) + (t+1)) : Agrees P Q f g z := by
      apply outside
      intro i hi
      by_contra! bad
      have h' := D.triangle i z x
      rw [D.symm z x] at h'
      exact some ⟨i,hi,by omega⟩
    have a := mt (agree x (by rw [D.self]; omega)).1.mp hx
    have b := mt (agree y (by omega)).1.mp hy
    have r := old.extend holes a b xy
    exact (keep_path D r (fun z hz => agree z (by omega))).mono (le_max_left _ _)

end Paper5.Reduction
