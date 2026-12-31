import Paper7.RecurrentGameValue

/-! # Paper 7 §§6.4–6.5. One exterior strategy for each oriented status

At an incoming edge the exterior is the first player on the reversed
board. At an outgoing or blank edge it is the second player. Both can be
implemented as second-player strategies on the interior-facing board.
-/

noncomputable section
open Set Function Classical Paper2.EdgeGame
namespace Paper7.Recurrent.Game
variable {n k : ℕ} (P : FreeScores n k) (D : Direction.Compass n)

def bill (a : Slot) (p q : Prop) (t : ℤ) : ℤ :=
  if p then val P D a True (t - (plan n (level n a)).height)
  else if q then -val P D (rev a) True t else val P D a False t

theorem bill_lt (hn : 2 ≤ n) (a : Slot) (p q : Prop) (t : ℤ) :
    bill P D a p q t < P.M := by
  rw [bill]
  split
  · exact (defensive_upper P D hn _ _ _).1
  split
  · have := (defensive_lower P D hn (rev a) True t).1
    omega
  · exact (defensive_upper P D hn _ _ _).1

structure Reply (a : Slot) (p q : Prop) (t : ℤ) (z : Raw) : Prop where
  safe : ∀ r, Good n a p q z r → Good n (rev a) q p (across a z) r
  paid : ∀ h : CompletePlay n a p q z,
    reward P D a (t - rise a h.point) h.point ≤ bill P D a p q t

theorem incoming (hn : 2 ≤ n) (a : Slot) (t : ℤ) :
    ∃ τ : Second ℕ, ∀ u, Reply P D a False True t (join n a u (againstFirst τ u)) := by
  obtain ⟨σ,hσ⟩ := lower P D (rev a) True t
  let τ : Second ℕ := fun r v => σ r (fun i => v i.castSucc)
  refine ⟨τ,fun u => ?_⟩
  let z := join n a u (againstFirst τ u)
  have le : val P D (rev a) True t ≤ pay P D (rev a) True False t (across a z) := by
    have e := hσ u
    rw [score,join_rev] at e
    exact e
  constructor
  · intro r h
    by_contra bad
    have loss : Lead n (rev (rev a)) False True (across (rev a) (across a z)) := by
      rw [rev_rev,back]
      exact ⟨r,h,bad⟩
    rw [pay_lose P D t loss] at le
    exact (not_lt.mpr le) (defensive_lower P D hn (rev a) True t).1
  · intro h
    change CompletePlay n a False True z at h
    have e : h.backwards.point = moveTo a h.point := Subtype.ext (across_smul a h.point)
    rw [pay_complete P D t h.backwards,e,reward_reverse] at le
    rw [bill,ite_false,ite_true]
    omega

theorem outgoing (hn : 2 ≤ n) (a : Slot) (p : Prop) (t : ℤ) :
    ∃ τ : Second ℕ, ∀ u, Reply P D a p False t (join n a u (againstFirst τ u)) := by
  let s := t - (if p then ((plan n (level n a)).height : ℤ) else 0)
  obtain ⟨τ,hτ⟩ := upper P D a p s
  refine ⟨τ,fun u => ?_⟩
  let z := join n a u (againstFirst τ u)
  have le : pay P D a p False s z ≤ val P D a p s := hτ u
  constructor
  · intro r h
    by_contra bad
    have fail : Lead n a p False z := ⟨r,h,bad⟩
    rw [pay,ite_eq_left fail] at le
    exact (not_lt.mpr le) (defensive_upper P D hn a p s).1
  · intro h
    change CompletePlay n a p False z at h
    have eq : t - rise a h.point = s := by
      obtain ⟨o,i⟩ := (h.1 _).status le_rfl
      simp only [s,rise,delta,CompletePlay.point,o,i,ite_false]
    have price : bill P D a p False t = val P D a p s := by
      by_cases hp : p
      · simp [s,bill,hp]
      · simp [s,bill,hp]
    rw [pay_complete P D s h] at le
    rw [eq,price]
    exact le

theorem strategy (hn : 2 ≤ n) (a : Slot) (p q : Prop) (sep : p → ¬q) (t : ℤ) :
    ∃ τ : Second ℕ, ∀ u, Reply P D a p q t (join n a u (againstFirst τ u)) := by
  by_cases h : q
  · rw [eq_false (fun f => sep f h),eq_true h]
    exact incoming P D hn a t
  · rw [eq_false h]
    exact outgoing P D hn a p t

end Paper7.Recurrent.Game
