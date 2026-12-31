import Paper7.BarrierRay
import Paper7.BarrierChain
import Paper7.BarrierWords

/-! # Paper 7 §12.1. The uniform distance bound on the rooted space -/

noncomputable section

open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Classical

namespace Paper7.TreeGame

variable {n : ℕ} [NeZero n]

def score (p : EdgeField n) : Score (Palette n) ℕ := fun c a b => p c (head c a b)

def nearDist (d : X n → ℕ) : Distance n := fun r c z =>
  d (if r then head c z.1 z.2 else turn c (head c z.1 z.2))

/-- Translate an exterior denial of the distance objective to the local
outward score in the tree. -/
theorem exterior_score (p : EdgeField n) (d : X n → ℕ)
    (i : Palette n) (r : Bool) (k : ℕ)
    (h : Outside r (fun z => ¬Goal (score p) (nearDist d) r i k z)) :
    ∃ f : Stream → Stream, Causal f ∧ ∀ a, let x := atEnd i r a (f a)
      value p i r x ≤ 0 ∧ (value p i r x = 0 → k < d x) := by
  cases r
  · obtain ⟨τ,hτ⟩ := h
    refine ⟨againstFirst τ,causal_second τ,fun a => ?_⟩
    have hh := hτ a
    simp [Goal,inward,score,nearDist,value,atEnd,invol i _] at hh ⊢
    omega
  · obtain ⟨σ,hσ⟩ := h
    refine ⟨againstSecond σ,causal_first σ,fun a => ?_⟩
    have hh := hσ a
    simp [Goal,inward,score,nearDist,value,atEnd] at hh ⊢
    omega

theorem outside_nonpositive {p : EdgeField n} (h : Neutral p) (i : Palette n) (r : Bool) :
    ∃ f : Stream → Stream, Causal f ∧ ∀ a, value p i r (atEnd i r a (f a)) ≤ 0 := by
  cases r
  · obtain ⟨τ,hτ⟩ := (h i).2
    exact ⟨againstFirst τ,causal_second τ,fun a => by
      simpa [value,atEnd,invol i _] using hτ a⟩
  · obtain ⟨σ,hσ⟩ := (h i).1
    exact ⟨againstSecond σ,causal_first σ,fun a => by simpa [value,atEnd] using hσ a⟩

omit [NeZero n] in
/-- The tested inward flow is bounded by the increase in path flow. -/
theorem path_increase {c : Palette n} {r : Bool} (A : Chain n c r) (p : EdgeField n)
    (hd : ∀ x, 0 ≤ div p x) (x : ℕ → X n)
    (hs : ∀ j, star (x j) = A.s j)
    (hx : ∀ j, turn (A.back (j+1)) (x j) = x (j+1))
    (side : ∀ j i, (A.s j).has i → i ≠ A.back j → i ≠ A.back (j+1) →
      value p i ((A.s j).role i) (x j) ≤ 0) (j) :
    p (A.back j) (x j) - value p c r (x j) ≤ p (A.back (j+1)) (x (j+1)) := by
  let S := (A.s j).activeSet
  let i := A.back j
  let k := A.back (j+1)
  have ne : k ≠ i := fun e =>
    (A.s j).unique (A.incoming j) (show i ∈ (A.s j).out from e ▸ A.outgoing j)
  have hi : i ∈ S := Finset.mem_union_left _ (A.incoming j)
  have hk : k ∈ S.erase i := Finset.mem_erase.mpr
    ⟨ne,Finset.mem_union_right _ (A.outgoing j)⟩
  have hc : c ∈ (S.erase i).erase k := Finset.mem_erase.mpr
    ⟨(A.diff _).symm,Finset.mem_erase.mpr ⟨(A.diff _).symm,Finset.mem_union.mpr (A.side j)⟩⟩
  have h := hd (x j)
  rw [← sum_value,hs] at h
  let v := fun a => value p a ((A.s j).role a) (x j)
  change 0 ≤ ∑ a ∈ S, v a at h
  rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ _ hk,
    ← Finset.add_sum_erase _ _ hc] at h
  have small : ∑ a ∈ ((S.erase i).erase k).erase c, v a ≤ 0 := by
    apply Finset.sum_nonpos
    intro a ha
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp ha).2
    obtain ⟨hne',ha⟩ := Finset.mem_erase.mp ha
    exact side j a (Finset.mem_union.mp ha) hne' hne
  have main : 0 ≤ v i + v k + v c := by omega
  unfold v i k at main
  rw [A.back_role,A.front_role,A.role] at main
  change 0 ≤ -p _ _ + p _ (turn _ _) + value p c r _ at main
  rw [hx] at main
  omega

/-- §13.1. A Borel bound propagated by an arbitrary function along arrows.
The running maximum g ensures that the j-th test dominates every trajectory
whose initial value was at most j. -/
theorem controlled_bound (hn : 2 ≤ n) (p : EdgeField n)
    (hp : ∀ i, Measurable (p i)) (opt : Neutral p) (hd : ∀ x, 0 ≤ div p x)
    (bounded : ∃ B : ℤ, ∀ i x, p i x ≤ B)
    (d : X n → ℕ) (hmd : Measurable d) (fwd : ℕ → ℕ)
    (bound : ∀ x i, i ∈ (star x).out → d (turn i x) ≤ fwd (d x)) :
    ∃ K, ∀ r c, Inside r (Goal (score p) (nearDist d) r c K) := by
  let g := fun t => (Finset.range (t+1)).sup fwd
  let budget := fun j => g^[j] j
  have hm (i) : Measurable (Function.uncurry (score p i)) := (hp i).comp (measurable_head i)
  have hd' (r i) : Measurable (nearDist d r i) := by
    cases r
    · exact hmd.comp ((continuous_turn _).measurable.comp (measurable_head _))
    · exact hmd.comp (measurable_head _)
  have individual (r c) : ∃ K, Inside r (Goal (score p) (nearDist d) r c K) := by
    by_contra! bad
    obtain ⟨A⟩ := chain_exists hn c r
    have ext (j : ℕ) (i : Palette n) : ∃ f : Stream → Stream, Causal f ∧ ∀ a,
        let x := atEnd i ((A.s j).role i) a (f a)
        value p i ((A.s j).role i) x ≤ 0 ∧ (i = c →
          value p i ((A.s j).role i) x = 0 → budget j < d x) := by
      by_cases e : i = c
      · subst i
        have denied := (determined _ _ (goal_measurable hm hd' r c (budget j))).resolve_left (bad _)
        obtain ⟨f,hf,h⟩ := exterior_score p d c r (budget j) denied
        rw [A.role]
        exact ⟨f,hf,fun a => ⟨(h a).1,fun _ => (h a).2⟩⟩
      obtain ⟨f,hf,h⟩ := outside_nonpositive opt i ((A.s j).role i)
      exact ⟨f,hf,fun a => ⟨h a,fun he => (e he).elim⟩⟩
    choose f hf haveF using ext
    obtain ⟨x,hs,hx,play⟩ := A.joined f hf
    have cost (j i) (hi : (A.s j).has i) (ha : i ≠ A.back j) (hb : i ≠ A.back (j+1)) :
        value p i ((A.s j).role i) (x j) ≤ 0 ∧ (i = c →
          value p i ((A.s j).role i) (x j) = 0 → budget j < d (x j)) := by
      obtain ⟨a,h⟩ := play j i hi ha hb
      rw [← h]
      exact haveF j i a
    let F := fun j => p (A.back j) (x j)
    have step (j) : F j - value p c r (x j) ≤ F (j+1) :=
      path_increase A p hd x hs hx (fun j i h ha hb => (cost j i h ha hb).1) j
    have test (j) : value p c r (x j) ≤ 0 ∧
        (value p c r (x j) = 0 → budget j < d (x j)) := by
      have h := cost j c (A.side j) (A.diff j).symm (A.diff (j+1)).symm
      rw [A.role] at h
      exact ⟨h.1,h.2 rfl⟩
    obtain ⟨B,hB⟩ := bounded
    obtain ⟨N,hN⟩ := plateau F B (fun _ => hB _ _) (fun j => by
      have := step j
      have := (test j).1
      omega)
    have lip (j t : ℕ) (ht : d (x 0) ≤ t) : d (x j) ≤ g^[j] t := by
      induction j with
      | zero => exact ht
      | succ j ih =>
        rw [Function.iterate_succ_apply',← hx]
        exact (bound _ _ (by rw [hs]; exact A.outgoing j)).trans
          (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le ih)))
    let j := N + d (x 0)
    have eq := hN j (by unfold j; omega)
    have h := step j
    have h₀ := (test j).1
    have h₁ := (test j).2 (by omega)
    exact h₁.not_ge (lip j j (by unfold j; omega))
  choose k hk using fun i : Bool × Palette n => individual i.1 i.2
  refine ⟨Finset.univ.sup k,fun r c => (hk (r,c)).mono ?_⟩
  intro z hz
  rcases hz with h | ⟨h,e⟩
  · exact .inl h
  exact .inr ⟨h,e.trans (Finset.le_sup (Finset.mem_univ _))⟩

/-- §12.1 on the concrete rooted tree space. -/
theorem distance_bound (hn : 2 ≤ n) (p : EdgeField n)
    (hp : ∀ i, Measurable (p i)) (opt : Neutral p) (hd : ∀ x, 0 ≤ div p x)
    (bounded : ∃ B : ℤ, ∀ i x, p i x ≤ B)
    (d : X n → ℕ) (hmd : Measurable d) (dist : GraphDistance turn d) :
    ∃ K, ∀ r c, Inside r (Goal (score p) (nearDist d) r c K) := by
  apply controlled_bound hn p hp opt hd bounded d hmd (fun t => t+1)
  intro x i _
  have h := dist.upper i (turn i x)
  rw [invol] at h
  exact h

end Paper7.TreeGame
