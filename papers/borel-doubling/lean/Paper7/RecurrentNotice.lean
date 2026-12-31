import Paper7.RecurrentGameReply

/-! # Paper 7 §§6.1 and 6.4. What a player knows

A target test on the opposite side is read there even sooner than
the same test measured from the current endpoint. Conversely a step
away from the endpoint leaves the whole landing pattern still unseen.
-/

noncomputable section
open Function Set Classical Paper2.EdgeGame
namespace Paper7.Recurrent
variable {n j : ℕ} {q : Word × ℕ}

/-- The announcement from the opposite endpoint strictly precedes this test. -/
theorem known_across (a : Slot) (v : Γ) (hq : q ∈ (plan n j).patch)
    (across : ¬Away a (v * FreeGroup.mk q.1)) :
    reveal n (edge (rev a) * (v * FreeGroup.mk q.1)) q.2 < reveal n v j := by
  have h := ((away_opposite a _).mpr across).cost n
  rw [rev_rev,edge_rev,mul_inv_cancel_left,rev_level] at h
  have seen := target_known v hq
  rw [edge_rev]
  unfold reveal at *
  omega

/-- At the outward announcement all older observations at its head are still ahead.
The prefix includes the new edge even after reducing the target word. -/
theorem fresh_head {a : Slot} (v : Γ) (step : v.toWord.getLast? ≠ some (rev a))
    (hq : q ∈ (plan n (level n a)).patch) :
    let y := v * edge a * FreeGroup.mk q.1
    v.toWord ++ [a] <+: y.toWord ∧ reveal n v (level n a) < reveal n y q.2 := by
  have start := reduced_step v a
  rw [ite_eq_right step] at start
  have h₁ : FreeGroup.IsReduced (v.toWord ++ [a]) := by
    rw [← start]
    exact FreeGroup.isReduced_toWord
  have old (b : Slot) (hb : b ∈ (FreeGroup.mk q.1).toWord) : level n b < level n a := by
    rw [FreeGroup.toWord_mk] at hb
    exact (level_lt _ _ _).mpr ((older n _ q hq).2 _ (FreeGroup.reduce.red.sublist.subset hb))
  have h₂ : FreeGroup.IsReduced ([a] ++ (FreeGroup.mk q.1).toWord) := by
    have h := FreeGroup.isReduced_toWord (x := FreeGroup.mk q.1)
    cases e : (FreeGroup.mk q.1).toWord with
    | nil => exact .singleton
    | cons b w =>
      rw [e] at h
      apply FreeGroup.isReduced_cons_cons.mpr
      refine ⟨fun eq => ?_, h⟩
      have lt := old b (by rw [e]; simp)
      have ne := (level_lt _ _ _).mp lt
      have le := (Rule.mem_slots.mp (slot_mem n a)).1
      omega
  have path : (v * edge a * FreeGroup.mk q.1).toWord =
      v.toWord ++ [a] ++ (FreeGroup.mk q.1).toWord := by
    rw [FreeGroup.toWord_mul, start, (h₁.append_overlap h₂ (by simp)).reduce_eq]
  refine ⟨⟨_, path.symm⟩, ?_⟩
  dsimp only [reveal,lengthAt]
  rw [path,weight_append,weight_append,show weight n Rule.length [a] =
    (plan n (level n a)).length by simp [weight]]
  have := length_lower n q.2
  omega

namespace Game
/-- Legality through round t is determined by the two histories through t.
This also covers illegal announcements and tests crossing the cut. -/
theorem good_history {a : Slot} {p q : Prop} {t : ℕ} {u v u' v' : Play ℕ}
    (hu : ∀ r ≤ t, u r = u' r) (hv : ∀ r ≤ t, v r = v' r)
    (ok : Good n a p q (join n a u v) t) : Good n a p q (join n a u' v') t := by
  have visible (x : Γ) (i : ℕ) (h : reveal n x i ≤ t) :
      join n a u' v' (x,i) = join n a u v (x,i) := by
    by_cases e : Away a x
    · simp only [join,ite_eq_left e,read,hu _ h]
    have le : reveal n (edge (rev a)*x) i ≤ t := by
      have cross := ((away_opposite a _).mpr e).cost n
      rw [rev_rev,edge_rev,mul_inv_cancel_left,rev_level] at cross
      rw [edge_rev]
      unfold reveal at *
      omega
    simp only [join,ite_eq_right e,read,hv _ le]
  constructor
  · intro h
    rw [Status,visible _ _ h]
    exact ok.status h
  · intro x hx i h
    rw [Local,visible _ _ h]
    obtain ⟨s,fit,sep,land⟩ := ok.stars x hx i h
    refine ⟨s,fit,sep,fun pos inc b hb => ?_⟩
    rw [visible _ _ ((target_known x hb).le.trans h)]
    exact land pos inc b hb
  · intro x hx b hy h k
    rw [Link,visible _ _ h,visible _ _ k]
    exact ok.edges x hx b hy h k

variable {k : ℕ} (P : FreeScores n k) (D : Direction.Compass n)

/-- Reversal lets the exterior player test a blank inward. As on an incoming
arrow, the exterior player ignores the current interior announcement. -/
theorem inward_blank (a : Slot) (t : ℤ) :
    ∃ τ : Second ℕ, ∀ u, pay P D a False False t (join n a u (againstFirst τ u))
      ≤ -val P D (rev a) False t := by
  obtain ⟨σ,hσ⟩ := lower P D (rev a) False t
  refine ⟨fun r v => σ r (fun i => v i.castSucc), fun u => ?_⟩
  have h := hσ u
  rw [score,join_rev] at h
  change val P D (rev a) False t ≤ pay P D (rev a) False False t
    (across a (join n a u (againstSecond σ u))) at h
  rw [pay_reverse] at h
  exact le_neg.mpr h

/-- Only the free configurations matter when comparing two cutoff parameters. -/
theorem same_on_free (a : Slot) (p : Prop) (s t : ℤ)
    (eq : ∀ x ∈ freePart n, Status n a p False x.val → P.F a s x = P.F a t x) :
    val P D a p s = val P D a p t := by
  refine Games.sameValue ?_ (optimum P D a p s).choose_spec
    (optimum P D a p t).choose_spec
  funext u v
  unfold score
  by_cases h : CompletePlay n a p False (join n a u v)
  · rw [pay_complete _ _ _ h,pay_complete _ _ _ h]
    by_cases f : h.point ∈ freePart n
    · simp only [reward,ite_eq_left f,eq _ f ((h.1 _).status le_rfl)]
    · simp only [reward,ite_eq_right f]
  · simp only [pay,dite_eq_right h]

/-- A zero score on all free plays suffices, regardless of its extension off Y. -/
theorem zero_on_free (hn : 2 ≤ n) (a : Slot) (p : Prop) (s : ℤ)
    (eq : ∀ x ∈ freePart n, Status n a p False x.val → P.F a s x = 0) : val P D a p s = 0 := by
  let t := -(P.R : ℤ)-1
  have h (x) : P.F a t x = 0 := P.low a t x (by unfold t; omega)
  exact (same_on_free P D a p s t (fun x hx st => (eq x hx st).trans (h x).symm)).trans
    (value_zero P D hn a p t h)

end Game
end Paper7.Recurrent
