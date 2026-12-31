import Paper6.MarkActualStep

/-! # Increase the new covering radius after the estimates of §9.4 -/

noncomputable section
namespace Paper6
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [MulAction Γ B] [MulAction Γ W]
  [TopologicalSpace B] [TopologicalSpace W] {S : Finset Γ}
  {D : Proper S} {R : Readings Γ B W}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m : ℕ}

namespace MarkSetup
variable {P : MarkSetup D R} {w z : ℕ → W} {t : ℕ → Test Γ B}

/-- After the one-insertion estimates replace R by max(R,s), and add
the same increment to Q. No earlier data are changed. -/
def widen (J : ℕ → Shape Γ) (n s : ℕ) : ℕ → Shape Γ :=
  Function.update J n { J n with R := max (J n).R s, q := (J n).q + (s - (J n).R) }

omit [Group Γ] in
theorem widen_eq (J : ℕ → Shape Γ) (n s : ℕ) :
    widen J n s n = { J n with R := max (J n).R s, q := (J n).q + (s - (J n).R) } :=
  Function.update_self _ _ _

omit [Group Γ] in
theorem widen_old (J : ℕ → Shape Γ) (n s : ℕ) : ∀ i < n, widen J n s i = J i :=
  fun _ hi => Function.update_of_ne hi.ne _ _

omit [Group Γ] in
theorem widen_bound (J : ℕ → Shape Γ) (n s : ℕ) : s ≤ (widen J n s n).R := by
  rw [widen_eq]
  exact le_max_right _ _

private theorem last {p : ℕ → Prop} (prev : ∀ i < n, p i) (now : p n) : ∀ i < n+1, p i := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact prev i h
  exact now

/-- Section 5.3 allows R to be increased. The shape, separation,
admissibility, list and cumulative spread at earlier scales are unchanged. -/
theorem widen_data {Δ : ℕ} (d : MarkData D J E Δ (n+1)) (s : ℕ) :
    MarkData D (widen J n s) E Δ (n+1) := by
  have h := Nat.lt_succ_self n
  have e := widen_old J n s
  have f : ∀ j < n, E j = E j := fun _ _ => rfl
  have old := d.transfer (Nat.le_succ n) e f
  have b : (widen J n s n).B = (J n).B := by rw [widen_eq]
  have i : (widen J n s n).inner = (J n).inner := by rw [widen_eq]
  have l (j) (hj : j < n+1) : (widen J n s j).L = (J j).L := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [e _ h]
    rw [widen_eq]
  refine ⟨?_,?_,?_,d.clopen,d.ne,?_,?_⟩
  · constructor
    · exact last old.geo.one (by rw [b]; exact d.geo.one n h)
    · exact last old.geo.inner (by rw [b,i]; exact (d.geo.inner n h).transfer e le_rfl)
    · exact fun j hj => (d.geo.gap j hj).trans_eq (l _ hj).symm
    · exact last old.geo.diam (by rw [widen_eq]; exact d.geo.diam _ h)
    · intro j k jk hk
      rw [l j (jk.trans_lt hk),l k hk]
      exact d.geo.mono j k jk hk
    · apply last old.geo.radius
      rw [widen_eq,Q_eq e le_rfl]
      exact (d.geo.radius n h).trans (le_max_left _ _)
  · constructor
    · exact last old.budget.pos (by rw [widen_eq]; exact d.budget.pos _ h)
    · exact last old.budget.bound (by rw [widen_eq]; exact d.budget.bound _ h)
    · exact last old.budget.spread (by rw [widen_eq]; exact d.budget.spread _ h)
    · apply last old.budget.size
      rw [width,widen_eq,Q_eq e le_rfl]
      have eq := d.budget.size n h
      unfold width T at *
      dsimp
      omega
  · constructor
    · apply last old.lists.cov
      rw [b,i]
      exact fun x hx => (d.lists.cov n h x hx).transfer e f le_rfl
    · exact last old.lists.child (by rw [i]; exact d.lists.child n h)
    · apply last old.lists.witness
      obtain ⟨M,hs,hw⟩ := d.lists.witness n h
      rw [i]
      exact ⟨M,hs.transfer e le_rfl,hw⟩
  · exact last old.loss_eq (by rw [widen_eq]; exact d.loss_eq n h)
  · exact last old.ball (by rw [b]; exact d.ball n h)

/-- The selected test used the preceding stage, so the original witness
is still valid after the increase of the covering radius. -/
theorem History.widen (H : P.History J E w t (n+1)) (s : ℕ) :
    P.History (widen J n s) E w t (n+1) := by
  have h := Nat.lt_succ_self n
  have e := widen_old J n s
  have f : ∀ j < n, E j = E j := fun _ _ => rfl
  have a : ∀ j < n, w j = w j := fun _ _ => rfl
  refine ⟨widen_data H.data s,last (H.transfer (Nat.le_succ n) e f a).entry ?_⟩
  exact (H.entry n h).transfer e f a rfl rfl (by rw [widen_eq]) (by rw [widen_eq])
    (by rw [widen_eq]) (by rw [widen_eq]; exact le_max_left _ _)

end MarkSetup
end Paper6
