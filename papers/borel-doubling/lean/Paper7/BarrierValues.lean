import Paper7.BarrierGame

/-! # Paper 7, §§8.3 and 11.2. Rigidity at the last cutoff

An integer median cannot rise above zero. The congruence test needed for
clopen division and the sharper terminal bound for density are instances
of the same argument. In the density case the modulus is one.
-/

open Paper2.EdgeGame Paper7.Threshold

namespace Paper7.Barrier

variable {n R : ℕ}

/-- The median of the odd palette is attained. -/
theorem median_attained (f : Palette n → ℤ) : ∃ c, f c = median f := by
  let U := Finset.univ.filter fun c => median f ≤ f c
  let V := Finset.univ.filter fun c => f c ≤ median f
  by_contra h
  have hd : Disjoint U V := Finset.disjoint_left.mpr fun c hu hv =>
    h ⟨c,le_antisymm (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hu).2⟩
  have hcard := (U ∪ V).card_le_univ
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hcard
  have hU : 2*n+1 ≤ U.card := (isMedian_median f).1
  have hV : 2*n+1 ≤ V.card := (isMedian_median f).2
  omega

/-- A star estimate, with the two lists allowed to use different parameters. -/
def Balance (f g : Palette n → ℤ) (k : ℤ) : Prop :=
  ∀ I O : Finset (Palette n), I.card = n → O.card = n+1 → Disjoint I O →
    (∑ i ∈ I, f i) - (∑ j ∈ O, g j) ≤ k

theorem Balance.medians {f g : Palette n → ℤ} {k : ℤ} (h : Balance f g k) :
    (n:ℤ) * median f ≤ (n+1:ℤ) * median g + k := by
  obtain ⟨I,O,hi,ho,hd,_,_,hl,hu⟩ := median_totals f g g (fun _ => le_rfl)
    ∅ (a := n) (b := n+1) (by simp; omega)
  push_cast at hu
  linarith only [hl,hu,h I O hi ho hd]

/-- Equality at the median forces every color to have that value. Include
a putative exceptional color first on its own side of the median. -/
theorem Balance.rigid (hn : 0 < n) {f : Palette n → ℤ}
    (h : Balance f f (-median f)) (c : Palette n) : f c = median f := by
  let U := Finset.univ.filter fun i => median f ≤ f i
  let V := Finset.univ.filter fun i => f i ≤ median f
  have hU : 2*n+1 ≤ U.card := (isMedian_median f).1
  have hV : 2*n+1 ≤ V.card := (isMedian_median f).2
  have high : ∀ i ∈ U, median f ≤ f i := fun i hi => (Finset.mem_filter.mp hi).2
  have low : ∀ i ∈ V, f i ≤ median f := fun i hi => (Finset.mem_filter.mp hi).2
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have hc : {c} ⊆ V := Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt.le⟩)
    obtain ⟨O,I,ho,hi,hd,hc',hv,hu⟩ := pools (a := n+1) (b := n)
      hc (by simp) (by omega) (show n+1+n ≤ U.card by omega)
    have hl := Finset.sum_le_sum (s := I) (fun i h => high i (hu h))
    have hs := Finset.sum_lt_sum (s := O) (fun i h => low i (hv h))
      ⟨c,hc' (Finset.mem_singleton_self _),lt⟩
    simp only [Finset.sum_const,nsmul_eq_mul,hi,ho,Nat.cast_add,Nat.cast_one] at hl hs
    linarith only [hl,hs,h I O hi ho hd.symm]
  · have hc : {c} ⊆ U := Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gt.le⟩)
    obtain ⟨I,O,hi,ho,hd,hc',hu,hv⟩ := pools (a := n) (b := n+1)
      hc (by simp; omega) (by omega) (show n+(n+1) ≤ V.card by omega)
    have hs := Finset.sum_lt_sum (s := I) (fun i h => high i (hu h))
      ⟨c,hc' (Finset.mem_singleton_self _),gt⟩
    have hl := Finset.sum_le_sum (s := O) (fun i h => low i (hv h))
    simp only [Finset.sum_const,nsmul_eq_mul,hi,ho,Nat.cast_add,Nat.cast_one] at hl hs
    linarith only [hl,hs,h I O hi ho hd]

/-- Below the final cutoff, every legal estimate is strictly below n.
At the last step the terminal budget is m, and each value is −m modulo k.
For density take m = 0 and k = 1. -/
theorem final_value (hn : 0 < n) (b : ℤ → Palette n → ℤ)
    (low : ∀ t < -(R:ℤ), ∀ c, b t c = 0)
    (high : ∀ c, b ((R:ℤ)+1) c = b R c)
    (budget : ∀ t, ∃ q : ℤ, q < n ∧ Balance (b t) (b (t-1)) q)
    {m k : ℕ} (hk : m < k) (terminal : Balance (b ((R:ℤ)+1)) (b R) m)
    (res : ∀ c, (b R c + m) % (k:ℤ) = 0) :
    ∀ c, b R c = -(m:ℤ) := by
  have last : Balance (b R) (b R) m := by rwa [funext high] at terminal
  have nonpos : ∀ t, median (b t) ≤ 0 := by
    refine by_height (P := fun t => median (b t) ≤ 0) (-(R:ℤ)) ?_ ?_
    · intro t ht
      rw [funext (low t ht),median_const]
    · intro t _ ih
      obtain ⟨q,hq,hs⟩ := budget t
      have prev := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ n+1 by omega)
        (ih (t-1) (by omega))
      by_contra! hp
      have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ median (b t) by omega)
        (Int.natCast_nonneg n)
      linarith only [h₁,hs.medians,hq,prev]
  have bound : -(m:ℤ) ≤ median (b R) := by linarith only [last.medians]
  obtain ⟨i,hi⟩ := median_attained (b R)
  have h := res i
  rw [hi,Int.emod_eq_of_lt (by omega) (by have := nonpos R; omega)] at h
  have eq : (m:ℤ) = -median (b R) := by omega
  rw [eq] at last
  intro c
  rw [last.rigid hn c]
  omega

/-- A joint score bound before substituting the game values. -/
def Test (p q : Score (Palette n) ℕ) (b : ℤ) : Prop :=
  ∀ I O : Finset (Palette n), I.card = n → O.card = n+1 → Disjoint I O →
    ∃ v : View (Palette n) ℕ, ∀ u,
      (∑ i ∈ I, p i (branch u i) (center v u i)) -
      (∑ i ∈ O, q i (center v u i) (branch u i)) ≤ b

theorem Test.transfer {p q : Score (Palette n) ℕ} {b : ℤ}
    (h : Test p q b) {f g : Palette n → ℤ}
    (lo : ∀ c, Lower p c (f c)) (hi : ∀ c, Upper q c (g c)) : Balance f g b := by
  intro I O hI hO hd
  obtain ⟨v,hv⟩ := h I O hI hO hd
  exact Games.jointBound p q f g lo hi I O hd v b hv

/-- Both optimal strategies played together realize the value. -/
theorem attained {C : Type} {p : Score C ℕ} {c : C} {b : ℤ}
    (lo : Lower p c b) (hi : Upper p c b) : ∃ x y, p c x y = b := by
  obtain ⟨σ,hs⟩ := lo
  obtain ⟨τ,ht⟩ := hi
  obtain ⟨x,y,hx,hy⟩ := compatibility σ τ
  have h₁ := hs y
  have h₂ := ht x
  rw [← hx] at h₁
  rw [← hy] at h₂
  exact ⟨x,y,le_antisymm h₂ h₁⟩

/-- Common hypotheses for the games with destination cutoff. The terminal
estimate is the ordinary uncut inward flow bound. -/
structure CutGames (n R m : ℕ) where
  p : ℤ → Score (Palette n) ℕ
  meas : ∀ t c, Measurable (Function.uncurry (p t c))
  bound : ∀ t c, ∃ B : ℤ, ∀ x y, -B ≤ p t c x y ∧ p t c x y ≤ B
  low : ∀ t < -(R:ℤ), ∀ c x y, p t c x y = 0
  high : ∀ c, p ((R:ℤ)+1) c = p R c
  stars : ∀ t, ∃ z : ℤ, z < n ∧ Test (p t) (p (t-1)) z
  terminal : Test (p ((R:ℤ)+1)) (p R) m

/-- §§8.3 and 11.2. The exterior player can enforce the appropriate half
of the terminal value on every incident edge. -/
theorem CutGames.optimal {m k : ℕ} (A : CutGames n R m) (hn : 0 < n)
    (hk : m < k) (res : ∀ c x y, (A.p R c x y + m) % (k:ℤ) = 0) :
    ∀ c, Lower (A.p R) c (-(m:ℤ)) ∧ Upper (A.p R) c (-(m:ℤ)) := by
  choose b hb using fun t c => Games.integerValue (A.p t) (A.meas t) c (A.bound t c)
  have eq : ∀ c, b R c = -(m:ℤ) := by
    apply final_value (R := R) hn b _ _ _ hk
    · exact A.terminal.transfer (fun c => (hb _ c).1) (fun c => (hb _ c).2)
    · intro c
      obtain ⟨x,y,h⟩ := attained (hb R c).1 (hb R c).2
      rw [← h]
      exact res c x y
    · intro t ht c
      obtain ⟨x,y,h⟩ := attained (hb t c).1 (hb t c).2
      exact h.symm.trans (A.low t ht c x y)
    · intro c
      exact Games.sameValue (A.high c) (hb _ _) (hb _ _)
    · intro t
      obtain ⟨q,hq,hs⟩ := A.stars t
      exact ⟨q,hq,hs.transfer (fun c => (hb _ c).1) (fun c => (hb _ c).2)⟩
  intro c
  rw [← eq c]
  exact hb R c

theorem CutGames.neutral (A : CutGames n R 0) (hn : 0 < n) :
    ∀ c, Lower (A.p R) c 0 ∧ Upper (A.p R) c 0 := by
  simpa using A.optimal hn (k := 1) (by decide) (by simp)

end Paper7.Barrier
