import Paper1.Example66

/-!
# Paper 1: one space for all graphs (Proposition 6.2)

`proposition62` is the statement of the paper. One space `Y` works for all graphs over the action whose edges
use group elements of bounded length. If such a graph satisfies `T(e, t₀)` for some `e > 0`, then its labels
have a clopen perfect matching on the whole space. The bounds depend on a number `n` that is recorded together
with the sheet, and `n` takes all values. `exists_one_space` adds the statements of Section 6.6 and the
clopen cover of the three sheets for the same space.
-/

namespace Paper1

open Topology

/-- **Clopen matchings for all graphs with a positive margin.** Here `Λ` is any countable discrete set of
sheets. The labels satisfy (LS), their moves have length at most some `r`, and the graph satisfies
`T(e, t₀)` for some `e > 0`. Then there is a clopen perfect matching on the whole space. -/
def MatchesAllGraphs.{u, v} (Y : SubMulAction (FreeGroup Bool) Boundary) : Prop :=
  ∀ (Λ : Type u) (ι : Type v) [Countable Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
    (h : ι → PartialHomeomorph (Λ × Y) (Λ × Y)) (r : ℕ) (e : ℝ) (t₀ : ℕ),
    (∀ i, ∀ p ∈ (h i).source, h i p ≠ p) → LS h →
    (∀ i, ∀ p ∈ (h i).source, ∃ g : FreeGroup Bool, g.norm ≤ r ∧ g • p.2 = (h i p).2) →
    0 < e → T (labelGraph h) e t₀ →
    ∃ P : ι → Set (Λ × Y),
      (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s

/-- **Proof of Proposition 6.2, the covers.** The bound number `j` on the sheet `(n, l)` is `n (j² + 1)`. Take
an integer `M ≥ t₀` with `M > 4 / e`, the cutoffs `t_j = M j²` and `n = 2 r M`. -/
theorem ClopenCover.matchesAllGraphs.{u, v}
    (C : ClopenCover (ℕ × ℕ) fun p j => p.1 * (j ^ 2 + 1)) : MatchesAllGraphs.{u, v} C.space := by
  intro Λ ι _ _ _ h r e t₀ hne hLS hr he hT
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat Λ
  -- a constant for the cutoffs `t_j = M j²`
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / e)
  let t : ℕ := max 1 t₀
  let M : ℕ := max t k
  have hkM : (k : ℝ) ≤ M := by exact_mod_cast le_max_right t k
  have hM0 : (0 : ℝ) < M := (div_pos (by norm_num) he).trans (hk.trans_le hkM)
  have hMe : 4 * ((1 : ℕ) : ℝ) / M < e := by
    rw [Nat.cast_one, mul_one, div_lt_iff₀ hM0]
    have h1 : 4 / e < M := hk.trans_le hkM
    rwa [div_lt_iff₀ he, mul_comm] at h1
  have hT' : T (labelGraph h) e t := T_iff.2 ((T_iff.1 hT).mono le_rfl (le_max_right 1 t₀))
  -- the sheet `l` of the graph gets the name `(n, c l)`
  let n : ℕ := 2 * r * M
  let c' : Λ → ℕ × ℕ := fun l => (n, c l)
  have hc' : Function.Injective c' := fun l l' h1 => hc (congrArg Prod.snd h1)
  have hadj : ∀ p q, (labelGraph h).Adj p q → ∃ g : FreeGroup Bool, g.norm ≤ r ∧ g • p.2 = q.2 := by
    intro p q hpq
    unfold labelGraph at hpq
    rw [SimpleGraph.fromRel_adj] at hpq
    rcases hpq.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hr i p hi
    · obtain ⟨g, h1, h2⟩ := hr i q hi
      refine ⟨g⁻¹, ?_, ?_⟩
      · rwa [FreeGroup.norm_inv_eq]
      · rw [← h2, inv_smul_smul]
  have hsep : ∀ j, ∀ x ∈ C.placed c' (j + 1), ∀ y ∈ C.placed c' (j + 1), x ≠ y →
      ((2 * quadratic t M (j + 1) : ℕ) : ℕ∞) < (labelGraph h).edist x y := by
    intro j x hx y hy hxy
    refine C.placed_separated hc' hadj ?_ x hx y hy hxy
    rw [hx.1]
    change r * (2 * (M * (j + 1) ^ 2)) ≤ 2 * r * M * ((j + 1) ^ 2 + 1)
    calc r * (2 * (M * (j + 1) ^ 2)) = 2 * r * M * (j + 1) ^ 2 := by ring
      _ ≤ 2 * r * M * ((j + 1) ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  obtain ⟨h1, h2⟩ := quadratic_cutoffs (e := e) (C := M) (m₀ := 1) (fun _ => 1)
    (by exact_mod_cast hM0) (fun _ => le_rfl) hMe
  exact theoremC_c_everywhere isTopologicalBasis_isClopen h hne hLS (quadratic t M) (fun _ => 1)
    (le_max_left 1 t₀) hT' (quadratic_mono (le_max_left t k)) (fun _ => le_rfl) h1 h2 (C.placed c')
    (fun j => (C.isClopen_placed c' (j + 1)).1) hsep
    (fun j => return_bound_of_clopen (C.isClopen_placed c' (j + 1)) (hsep j)) (C.iUnion_placed c')

/-- **One space for all graphs.** One space `Y` has all the properties in Sections 6.5 and 6.6, and every
graph over the action with a positive margin and moves of bounded length has a clopen perfect matching on
the sheets over `Y`. -/
theorem exists_one_space.{u, v, w} : ∃ Y : SubMulAction (FreeGroup Bool) Boundary,
    IsExample65 Y ∧ IsExample66.{w} Y ∧ MatchesAllGraphs.{u, v} Y := by
  obtain ⟨C⟩ := exists_clopenCover (ℕ × ℕ) fun p j => p.1 * (j ^ 2 + 1)
  refine ⟨C.space, ?_, C.isExample66, C.matchesAllGraphs⟩
  -- the three sheets of Section 6.5 get names `(52, c a)`, where `52 = 2 r M` for `r = 2` and `M = 13`
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat ThreeSheets
  have hc' : Function.Injective fun a => (52, c a) := fun a b h => hc (congrArg Prod.snd h)
  refine C.isExample65 hc' fun a j => ?_
  change 2 * (2 * (13 * (j + 1) ^ 2)) ≤ 52 * ((j + 1) ^ 2 + 1)
  omega

/-- **Proposition 6.2 (one space for all graphs).** There is an invariant `G_δ` set `Y` in the boundary on
which the free group acts freely, with every orbit dense in `Y`. If a graph on countably many copies of `Y`
has labels with (LS) whose moves have length at most a fixed `r`, and if it satisfies `T(e, t₀)` for some
`e > 0`, then it has a clopen perfect matching. -/
theorem proposition62.{u, v} : ∃ Y : SubMulAction (FreeGroup Bool) Boundary,
    IsGδ (Y : Set Boundary) ∧ IsFreeAction (FreeGroup Bool) Y ∧
      (∀ y : Y, Dense (MulAction.orbit (FreeGroup Bool) y)) ∧ MatchesAllGraphs.{u, v} Y := by
  obtain ⟨Y, h1, _, h2⟩ := exists_one_space.{u, v, 0}
  exact ⟨Y, h1.isGδ, h1.isFreeAction, h1.dense_orbit, h2⟩

end Paper1
