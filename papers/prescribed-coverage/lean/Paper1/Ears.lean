import Paper1.Basic
import Mathlib.Topology.Clopen

/-!
# Paper 1: ears and the rule for removing copies (Lemma 3.3 and Section 4.2)
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- Vertices reached from `P` by at most `r` edges inside `W`. -/
def ball (G : SimpleGraph V) (W P : Set V) : ℕ → Set V
  | 0 => P
  | r + 1 => ball G W P r ∪ {z | z ∈ W ∧ ∃ y ∈ ball G W P r, G.Adj y z}

theorem ball_succ_of_adj {P : Set V} {r : ℕ} {y z : V} (hy : y ∈ ball G W P r) (hz : z ∈ W)
    (h : G.Adj y z) : z ∈ ball G W P (r + 1) := Or.inr ⟨hz, y, hy, h⟩

theorem ball_mono {P : Set V} {r s : ℕ} (h : r ≤ s) : ball G W P r ⊆ ball G W P s := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- An infinite path from `v` whose first, third, fifth, ... edges belong to the matching. -/
structure IsRay (G : SimpleGraph V) (m : V → V) (W : Set V) (v : V) (ρ : ℕ → V) : Prop where
  zero : ρ 0 = v
  inj : Function.Injective ρ
  partner : ∀ j, ρ (2 * j + 1) = m (ρ (2 * j))
  mem : ∀ n, ρ n ∈ W
  adj : ∀ n, G.Adj (ρ n) (ρ (n + 1))

variable {m : V → V}

/-- A ray leaves every finite set; take the first time it does. -/
theorem IsRay.exists_first_exit {v : V} {ρ : ℕ → V} (h : IsRay G m W v ρ) (R : Finset V) :
    ∃ L, (∀ i < L, ρ i ∈ R) ∧ ρ L ∉ R := by
  classical
  have hex : ∃ n, ρ n ∉ R := by
    by_contra hcon
    have hall : ∀ n, ρ n ∈ R := fun n => by_contra fun hn => hcon ⟨n, hn⟩
    exact Set.infinite_range_of_injective h.inj
      (R.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
  exact ⟨Nat.find hex, fun i hi => not_not.1 (Nat.find_min hex hi), Nat.find_spec hex⟩

/-- Follow a finite path of whole pairs, then a ray that avoids it. -/
theorem IsRay.concat {s ρ : ℕ → V} {l : ℕ} {w : V} (hl : 0 < l)
    (hsinj : ∀ a < 2 * l, ∀ b < 2 * l, s a = s b → a = b)
    (hspartner : ∀ j < l, s (2 * j + 1) = m (s (2 * j))) (hsmem : ∀ n < 2 * l, s n ∈ W)
    (hsadj : ∀ n, n + 1 < 2 * l → G.Adj (s n) (s (n + 1))) (hρ : IsRay G m W w ρ)
    (hjoin : G.Adj (s (2 * l - 1)) w) (hdisj : ∀ a < 2 * l, ∀ b, s a ≠ ρ b) :
    IsRay G m W (s 0) (fun n => if n < 2 * l then s n else ρ (n - 2 * l)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hl]
  · intro a b hab
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · exact hsinj a ha b hb hab
    · exact absurd hab (hdisj a ha _)
    · exact absurd hab.symm (hdisj b hb _)
    · have := hρ.inj hab
      omega
  · intro j
    by_cases hj : j < l
    · rw [if_pos (by omega), if_pos (by omega)]
      exact hspartner j hj
    · rw [if_neg (by omega), if_neg (by omega), show 2 * j + 1 - 2 * l = 2 * (j - l) + 1 by omega,
        show 2 * j - 2 * l = 2 * (j - l) by omega]
      exact hρ.partner _
  · intro n
    split_ifs with h
    exacts [hsmem n h, hρ.mem _]
  · intro n
    rcases lt_trichotomy (n + 1) (2 * l) with h | h | h
    · rw [if_pos (by omega), if_pos h]
      exact hsadj n h
    · rw [if_pos (by omega), if_neg (by omega), show n + 1 - 2 * l = 0 by omega, hρ.zero,
        show n = 2 * l - 1 by omega]
      exact hjoin
    · rw [if_neg (by omega), if_neg (by omega), show n + 1 - 2 * l = (n - 2 * l) + 1 by omega]
      exact hρ.adj _

variable [TopologicalSpace V]

/-- What Section 4.1 provides. `N j a` is a set of points lying over `a` from which `j` more steps
can be lifted, and `lam a b` applies the label chosen for the edge from `a` to `b`. -/
structure Lift (G : SimpleGraph V) (W : Set V) (N : ℕ → V → Set V) (lam : V → V → V → V) :
    Prop where
  sub : ∀ j a, N j a ⊆ W
  anti : ∀ j a, N (j + 1) a ⊆ N j a
  disj : ∀ a b z, z ∈ N 0 a → z ∈ N 0 b → a = b
  step : ∀ j a b z, a ∈ W → b ∈ W → G.Adj a b → z ∈ N (j + 1) a → lam a b z ∈ N j b
  adj : ∀ a b z, a ∈ W → b ∈ W → G.Adj a b → z ∈ N 1 a → G.Adj z (lam a b z)
  back : ∀ a b z, a ∈ W → b ∈ W → G.Adj a b → z ∈ N 1 a → lam b a (lam a b z) = z
  surj : ∀ j a z z', a ∈ W → z ∈ N (j + 1) a → z' ∈ W → G.Adj z z' →
    ∃ b ∈ W, G.Adj a b ∧ z' ∈ N j b
  clopen : ∀ a b P, a ∈ W → b ∈ W → G.Adj a b → IsClopen P → P ⊆ N 1 a →
    IsClopen (lam a b '' P)

theorem Lift.mono {N : ℕ → V → Set V} {lam : V → V → V → V} (h : Lift G W N lam) {i j : ℕ}
    (hij : i ≤ j) (a : V) : N j a ⊆ N i a := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (h.anti _ a).trans ih

/-- Moving a set across one edge: it stays clopen, uses one step, and moves distance one. -/
theorem Lift.image {N : ℕ → V → Set V} {lam : V → V → V → V} (h : Lift G W N lam) {a b : V}
    (ha : a ∈ W) (hb : b ∈ W) (hab : G.Adj a b) {P T : Set V} {j r : ℕ} (hP : IsClopen P)
    (hPN : P ⊆ N (j + 1) a) (hPT : P ⊆ ball G W T r) :
    IsClopen (lam a b '' P) ∧ lam a b '' P ⊆ N j b ∧ lam a b '' P ⊆ ball G W T (r + 1) := by
  have h1 : P ⊆ N 1 a := hPN.trans (h.mono (by omega) a)
  refine ⟨h.clopen a b P ha hb hab hP h1, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h.step j a b z ha hb hab (hPN hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact ball_succ_of_adj (hPT hz) (h.sub j b (h.step j a b z ha hb hab (hPN hz)))
      (h.adj a b z ha hb hab (h1 hz))

/-- One sweep along a path `σ 0, ..., σ L`: the points requested over earlier vertices are carried on to
the later ones. Over `σ i` they have moved by at most `i` edges. -/
theorem sweep {N : ℕ → V → Set V} {lam : V → V → V → V} (hN : Lift G W N lam) (T : Set V)
    (L j r : ℕ) (σ : ℕ → V) (B : ℕ → Set V) (hW : ∀ i ≤ L, σ i ∈ W)
    (hadj : ∀ i < L, G.Adj (σ i) (σ (i + 1)))
    (hB : ∀ i ≤ L, IsClopen (B i) ∧ B i ⊆ N (j + L) (σ i) ∧ B i ⊆ ball G W T r) :
    ∃ F : ℕ → Set V,
      (∀ i ≤ L, IsClopen (F i) ∧ B i ⊆ F i ∧ F i ⊆ N (j + (L - i)) (σ i) ∧
        F i ⊆ ball G W T (r + i)) ∧
      ∀ i < L, F (i + 1) = B (i + 1) ∪ lam (σ i) (σ (i + 1)) '' F i := by
  let F : ℕ → Set V := fun i =>
    Nat.rec (B 0) (fun i S => B (i + 1) ∪ lam (σ i) (σ (i + 1)) '' S) i
  have hF : ∀ i, F (i + 1) = B (i + 1) ∪ lam (σ i) (σ (i + 1)) '' F i := fun _ => rfl
  refine ⟨F, fun i => ?_, fun i _ => hF i⟩
  induction i with
  | zero =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := hB 0 hi
    exact ⟨h1, Set.Subset.rfl, h2, h3⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, _, h3, h4⟩ := ih (by omega)
    obtain ⟨b1, b2, b3⟩ := hB (i + 1) hi
    obtain ⟨i1, i2, i3⟩ := hN.image (hW i (by omega)) (hW (i + 1) hi) (hadj i (by omega))
      (j := j + (L - (i + 1))) h1 (by rwa [show j + (L - (i + 1)) + 1 = j + (L - i) by omega]) h4
    rw [hF]
    exact ⟨b1.union i1, Set.subset_union_left,
      Set.union_subset (b2.trans (hN.mono (by omega) _)) i2,
      Set.union_subset (b3.trans (ball_mono (by omega))) i3⟩

/-- **Removing copies of one ear** `σ 0, ..., σ L`. Given requested points `B i` over `σ i`, there is a
family of clopen sets that contain them and are carried onto each other along the ear. A copy of the ear
is a path with `L` edges, so its points have distance at most `L` from the requested one. -/
theorem ear_removal {N : ℕ → V → Set V} {lam : V → V → V → V} (hN : Lift G W N lam) (T : Set V)
    (L j r : ℕ) (σ : ℕ → V) (B : ℕ → Set V) (hW : ∀ i ≤ L, σ i ∈ W)
    (hadj : ∀ i < L, G.Adj (σ i) (σ (i + 1)))
    (hB : ∀ i ≤ L, IsClopen (B i) ∧ B i ⊆ N (j + L) (σ i) ∧ B i ⊆ ball G W T r) :
    ∃ A : ℕ → Set V,
      (∀ i ≤ L, IsClopen (A i) ∧ B i ⊆ A i ∧ A i ⊆ N j (σ i) ∧ A i ⊆ ball G W T (r + L)) ∧
      ∀ i < L, lam (σ (i + 1)) (σ i) '' A (i + 1) ⊆ A i ∧
        lam (σ i) (σ (i + 1)) '' A i ⊆ A (i + 1) := by
  -- sweep once in each direction
  obtain ⟨F, hF, hFs⟩ := sweep hN T L j r σ B hW hadj hB
  obtain ⟨F', hF', hFs'⟩ := sweep hN T L j r (fun i => σ (L - i)) (fun i => B (L - i))
    (fun i _ => hW _ (by omega)) (fun i hi => by
      have h := (hadj (L - (i + 1)) (by omega)).symm
      rwa [show L - (i + 1) + 1 = L - i by omega] at h) (fun i _ => hB _ (by omega))
  have hG : ∀ i ≤ L, IsClopen (F' (L - i)) ∧ B i ⊆ F' (L - i) ∧ F' (L - i) ⊆ N (j + i) (σ i) ∧
      F' (L - i) ⊆ ball G W T (r + (L - i)) := by
    intro i hi
    have h := hF' (L - i) (by omega)
    rwa [show L - (L - i) = i by omega] at h
  have hGs : ∀ i < L, F' (L - i) = B i ∪ lam (σ (i + 1)) (σ i) '' F' (L - (i + 1)) := by
    intro i hi
    have h := hFs' (L - (i + 1)) (by omega)
    rwa [show L - (i + 1) + 1 = L - i by omega, show L - (L - i) = i by omega,
      show L - (L - (i + 1)) = i + 1 by omega] at h
  refine ⟨fun i => F i ∪ F' (L - i), fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hF i hi
    obtain ⟨g1, _, g3, g4⟩ := hG i hi
    exact ⟨h1.union g1, h2.trans Set.subset_union_left,
      Set.union_subset (h3.trans (hN.mono (by omega) _)) (g3.trans (hN.mono (by omega) _)),
      Set.union_subset (h4.trans (ball_mono (by omega))) (g4.trans (ball_mono (by omega)))⟩
  · have ha := hW i (by omega)
    have hb := hW (i + 1) (by omega)
    have hab := hadj i hi
    obtain ⟨_, _, h3, _⟩ := hF i (by omega)
    obtain ⟨_, g2, _, _⟩ := hG i (by omega)
    obtain ⟨_, f2, _, _⟩ := hF i (by omega)
    obtain ⟨_, _, g3, _⟩ := hG (i + 1) (by omega)
    dsimp only
    constructor
    · rintro _ ⟨z, hz | hz, rfl⟩
      · rw [hFs i hi] at hz
        rcases hz with hz | ⟨y, hy, rfl⟩
        · refine Or.inr ?_
          rw [hGs i hi]
          exact Or.inr ⟨z, (hG (i + 1) (by omega)).2.1 hz, rfl⟩
        · rw [hN.back _ _ _ ha hb hab (hN.mono (by omega) _ (h3 hy))]
          exact Or.inl hy
      · refine Or.inr ?_
        rw [hGs i hi]
        exact Or.inr ⟨z, hz, rfl⟩
    · rintro _ ⟨z, hz | hz, rfl⟩
      · refine Or.inl ?_
        rw [hFs i hi]
        exact Or.inr ⟨z, hz, rfl⟩
      · rw [hGs i hi] at hz
        rcases hz with hz | ⟨y, hy, rfl⟩
        · refine Or.inl ?_
          rw [hFs i hi]
          exact Or.inr ⟨z, f2 hz, rfl⟩
        · rw [hN.back _ _ _ hb ha hab.symm (hN.mono (by omega) _ (g3 hy))]
          exact Or.inr hy

end Paper1
