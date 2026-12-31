import Paper10.Balls
import Paper10.FamilySum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Paper 10: alternating potentials (proof of Proposition 12)

Let `z z'` be an edge of a regular graph of degree `d ≥ 2` with an infinite component, and let the function `p` change its sign along every
other edge near `z`. If `p z ≠ 0`, then for every `r` there are at least `r + 1` points at distance at most `r` from `z` at which `|p|` has
the same value as at `z`. Otherwise the points that can be reached from `z` without the edge `z z'` form a finite set that is left by exactly
one edge. The sign of `p` gives its two sides, and the sums of the degrees on the two sides differ by one.
-/

namespace Paper10

open Set Function

variable {X : Type*} {G H : SimpleGraph X} {d r n : ℕ} {p : X → ℝ} {z z' : X}

/-- If the balls about `z` have at most `r` points for the radius `r`, then they stop growing before the radius `r`. -/
theorem exists_ball_stable (hfin : ∀ x, (H.neighborSet x).Finite) (h : (ball H r z).ncard ≤ r) : ∃ n < r, ball H (n + 1) z = ball H n z := by
  by_contra! h1
  have h2 : ∀ n ≤ r, n + 1 ≤ (ball H n z).ncard := by
    intro n hn
    induction n with
    | zero => rw [show ball H 0 z = {z} from rfl, ncard_singleton]
    | succ n ih =>
      have h3 : ball H n z ⊂ ball H (n + 1) z := (ball_mono (Nat.le_succ n)).ssubset_of_ne (h1 n hn).symm
      have h4 := ncard_lt_ncard h3 (finite_ball hfin)
      have h5 := ih (by omega)
      omega
  have := h2 r le_rfl
  omega

/-- The absolute value of `p` is constant on the balls of a graph along whose edges `p` changes its sign. -/
theorem abs_eq_of_mem_ball (h : ∀ x y, H.Adj x y → p x + p y = 0) {u : X} (hu : u ∈ ball H n z) : |p u| = |p z| := by
  induction n generalizing u with
  | zero => rw [show u = z from hu]
  | succ n ih =>
    rcases hu with hu | ⟨v, hv, e⟩
    · exact ih hu
    · have h1 := h v u e
      rw [← ih hv, show p u = -p v by linarith, abs_neg]

/-- **A finite set with one outgoing edge.** In a regular graph of degree `d ≥ 2` there is no finite set `D` that is left by exactly one edge
if `p` has no zeros on `D` and changes its sign along every edge inside `D`. -/
theorem no_single_edge (hreg : ∀ x, (G.neighborSet x).ncard = d) (hd : 2 ≤ d) {D : Set X}
    (hD : D.Finite) (hz : z ∈ D) (hz' : z' ∉ D) (hout : ∀ u ∈ D, ∀ v ∉ D, G.Adj u v ↔ u = z ∧ v = z') (h0 : ∀ u ∈ D, p u ≠ 0)
    (hp : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → p u + p v = 0) : False := by
  classical
  let F := hD.toFinset
  let σ : X → ℤ := fun u => if 0 < p u then 1 else -1
  -- the sum of the signs over the directed edges inside `D`
  let T : ℤ := ∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then σ u else 0
  have hσ : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → σ v = -σ u := fun u hu v hv e => by
    have h1 := hp u (hD.mem_toFinset.1 hu) v (hD.mem_toFinset.1 hv) e
    have h2 := h0 u (hD.mem_toFinset.1 hu)
    simp only [σ]
    split_ifs with h3 h4 h4
    · linarith
    · rfl
    · rfl
    · exact absurd (le_antisymm (not_lt.1 h4) (by linarith [not_lt.1 h3])) h2
  have hT : T = 0 := by
    have h1 : T = -T := by
      calc T = ∑ v ∈ F, ∑ u ∈ F, if G.Adj u v then σ u else 0 := Finset.sum_comm
        _ = ∑ v ∈ F, ∑ u ∈ F, -(if G.Adj v u then σ v else 0) := by
            refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => ?_
            by_cases e : G.Adj v u
            · rw [ite_eq_left e, ite_eq_left e.symm, hσ v hv u hu e]
            · rw [ite_eq_right e, ite_eq_right fun h => e h.symm, neg_zero]
        _ = -T := by simp only [Finset.sum_neg_distrib, T]
    omega
  -- the sum over all directed edges that start in `D`
  have h1 : ∀ u ∈ F, (d : ℤ) * σ u = (∑ v ∈ F, if G.Adj u v then σ u else 0) + if u = z then σ u else 0 := by
    intro u hu
    have huD : u ∈ D := hD.mem_toFinset.1 hu
    have h2 : ((F.filter fun v => G.Adj u v).card : ℤ) + (if u = z then 1 else 0) = d := by
      have h3 : G.neighborSet u = ((F.filter fun v => G.Adj u v : Finset X) : Set X) ∪ (if u = z then {z'} else ∅) := by
        ext v
        simp only [SimpleGraph.mem_neighborSet, mem_union, Finset.mem_coe, Finset.mem_filter, F, hD.mem_toFinset]
        by_cases hv : v ∈ D
        · constructor
          · exact fun e => .inl ⟨hv, e⟩
          · rintro (h | h)
            · exact h.2
            · split_ifs at h with h4
              · exact absurd (show v = z' from h) fun h => hz' (h ▸ hv)
              · exact absurd h (notMem_empty v)
        · rw [hout u huD v hv]
          split_ifs with h4
          · simp [hv, h4]
          · simp [hv, h4]
      have h4 := hreg u
      have h5 : Disjoint ((F.filter fun v => G.Adj u v : Finset X) : Set X) (if u = z then {z'} else ∅) := by
        refine Set.disjoint_left.2 fun v hv h => ?_
        have hvD : v ∈ D := hD.mem_toFinset.1 (Finset.mem_filter.1 hv).1
        split_ifs at h
        · exact hz' ((show v = z' from h) ▸ hvD)
        · exact h
      rw [h3, ncard_union_eq h5 (Finset.finite_toSet _) (by split_ifs <;> exact toFinite _), ncard_coe_finset] at h4
      rw [← h4]
      split_ifs <;> simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← h2]
    split_ifs <;> ring
  have h2 : (d : ℤ) * ∑ u ∈ F, σ u = σ z := by
    rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (hD.mem_toFinset.2 hz)]
    change T + σ z = σ z
    rw [hT, zero_add]
  have h3 : (d : ℤ) ∣ 1 := by
    have h4 : (d : ℤ) ∣ σ z := ⟨_, h2.symm⟩
    simp only [σ] at h4
    split_ifs at h4
    · exact h4
    · exact (dvd_neg.1 h4)
  have h4 := Int.le_of_dvd one_pos h3
  omega

/-- **Many points with the same absolute value.** Let `Sel` be a symmetric set of selected edges. Suppose that `z z'` is the only selected
edge that meets the ball of radius `r` about `z`, that the component of `z` is infinite, and that `p` changes its sign along every edge of
the component that is not selected. If `p z ≠ 0`, then at least `r + 1` points of the ball have the same value of `|p|` as `z`. -/
theorem many_points (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = d) (hd : 2 ≤ d) {Sel : X → X → Prop}
    (hSel : ∀ u v, Sel u v → Sel v u) (hsel : G.Adj z z') (hinf : {y | G.Reachable z y}.Infinite)
    (hp : ∀ u v, G.Reachable z u → G.Adj u v → ¬Sel u v → p u + p v = 0) (hz : p z ≠ 0)
    (hfar : ∀ u ∈ ball G r z, ∀ v, Sel u v → (u = z ∧ v = z') ∨ (u = z' ∧ v = z)) :
    r + 1 ≤ {u | u ∈ ball G r z ∧ |p u| = |p z|}.ncard := by
  -- the component without the selected edges
  let H : SimpleGraph X :=
    { Adj := fun u v => G.Adj u v ∧ ¬Sel u v ∧ G.Reachable z u
      symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2.1 (hSel _ _ h'), h.2.2.trans h.1.reachable⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hHfin : ∀ x, (H.neighborSet x).Finite := fun x => (hfin x).subset fun y h => h.1
  have hHG : ∀ {n u}, u ∈ ball H n z → u ∈ ball G n z := by
    intro n
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      rintro u (h | ⟨v, hv, e⟩)
      · exact .inl (ih h)
      · exact .inr ⟨v, ih hv, e.1⟩
  have hreach : ∀ {n u}, u ∈ ball G n z → G.Reachable z u := by
    intro n
    induction n with
    | zero => intro u h; rw [show u = z from h]
    | succ n ih =>
      rintro u (h | ⟨v, hv, e⟩)
      · exact ih h
      · exact (ih hv).trans e.reachable
  have habs : ∀ {n u}, u ∈ ball H n z → |p u| = |p z| :=
    abs_eq_of_mem_ball (H := H) fun u v (e : G.Adj u v ∧ ¬Sel u v ∧ G.Reachable z u) => hp u v e.2.2 e.1 e.2.1
  by_contra! h
  have h1 : (ball H r z).ncard ≤ r := by
    have h2 : ball H r z ⊆ {u | u ∈ ball G r z ∧ |p u| = |p z|} := fun u hu => ⟨hHG hu, habs hu⟩
    have h3 := ncard_le_ncard h2 ((finite_ball hfin).subset fun u hu => hu.1)
    omega
  obtain ⟨n, hn, h2⟩ := exists_ball_stable hHfin h1
  set D := ball H n z with hD
  have hDf : D.Finite := finite_ball hHfin
  have hzD : z ∈ D := mem_ball_self
  have hDr : ∀ u ∈ D, u ∈ ball G r z := fun u hu => ball_mono hn.le (hHG hu)
  -- only the edge `z z'` can leave `D`
  have h3 : ∀ u ∈ D, ∀ v ∉ D, G.Adj u v → u = z ∧ v = z' := by
    intro u hu v hv e
    have h4 : Sel u v := by
      by_contra h5
      exact hv (h2 ▸ .inr ⟨u, hu, e, h5, hreach (hDr u hu)⟩)
    exact (hfar u (hDr u hu) v h4).resolve_right fun h5 => hv (h5.2 ▸ hzD)
  have hz' : z' ∉ D := by
    intro hz'
    refine hinf (hDf.subset ?_)
    rintro y ⟨q⟩
    have h5 : ∀ {a b : X}, G.Walk a b → a ∈ D → b ∈ D := by
      intro a b q
      induction q with
      | nil => exact id
      | cons e _ ih => exact fun ha => ih (by_contra fun hb => hb ((h3 _ ha _ hb e).2 ▸ hz'))
    exact h5 q hzD
  refine no_single_edge hreg hd hDf hzD hz' (p := p) (fun u hu v hv => ⟨h3 u hu v hv, ?_⟩) (fun u hu h0 => ?_) fun u hu v hv e => ?_
  · rintro ⟨rfl, rfl⟩; exact hsel
  · have := habs hu
    rw [h0, abs_zero] at this
    exact hz (abs_eq_zero.1 this.symm)
  · refine hp u v (hreach (hDr u hu)) e fun h4 => ?_
    rcases hfar u (hDr u hu) v h4 with h5 | h5
    · exact hz' (h5.2 ▸ hv)
    · exact hz' (h5.1 ▸ hu)

end Paper10
