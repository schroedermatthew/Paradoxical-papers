import Paper7.Network

/-! # Paper 7, §14.1. A two-type interior for a fixed reserved color

Use disjoint color lists A and B. At even levels the incoming colors are
A and the internal outgoing colors are B, with the roles interchanged at
odd levels. Every internal contribution cancels in the sum over the two
rootings, even though distinct edges lead to the same rooted type. -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Classical
namespace Paper7.TreeGame.Network
variable {n : ℕ} [NeZero n]

theorem alternating (c : Palette n) (τ : Second ℕ) :
    ∃ (x : Bool → X n) (I : Bool → Finset (Palette n)),
      (∀ b, (star (x b)).inc = I b ∧ (star (x b)).out = insert c (I (!b))) ∧
      (∀ b, c ∉ I b) ∧ (∀ b i, i ∈ I b ∨ i ∈ I (!b) → turn i (x b) = x (!b)) ∧
      ∀ b, ∃ a, head c a (againstFirst τ a) = turn c (x b) := by
  obtain ⟨A,B,hA,hB,dis,ca,cb,_⟩ :=
    select_pools 0 0 {c} (a := n) (b := n) (by simp; omega)
  simp only [Finset.disjoint_singleton_left] at ca cb
  let I := fun b : Bool => if b then A else B
  have sz (b) : (I b).card = n := by cases b <;> simp [I,hA,hB]
  have no (b) : c ∉ I b := by cases b <;> simp [I,ca,cb]
  have hd (b) : Disjoint (I b) (I (!b)) := by
    cases b
    · exact dis.symm
    · exact dis
  let s := fun b => (⟨I b,insert c (I (!b)),sz b,by rw [Finset.card_insert_of_notMem
    (no _),sz],Finset.disjoint_insert_right.mpr ⟨no _,hd b⟩⟩ : Star n)
  let P := fun b i => i ∈ I b ∨ i ∈ I (!b)
  have links (b i) (h : P b i) : P (!b) i ∧ (!(!b)) = b ∧ Opp (s b) i (s (!b)) := by
    refine ⟨by simpa [P] using Or.symm h,by simp,?_⟩
    rcases h with h | h
    · exact .inr ⟨h,Finset.mem_insert_of_mem (by simpa)⟩
    · exact .inl ⟨Finset.mem_insert_of_mem h,h⟩
  obtain ⟨x,hs,hi,he⟩ := joined s (fun _ b => !b) P links
    (fun _ _ => againstFirst τ) (fun _ _ => causal_second τ)
  refine ⟨x,I,fun b => by rw [hs];exact ⟨rfl,rfl⟩,no,hi,fun b => ?_⟩
  obtain ⟨a,ha⟩ := he b c (.inr (Finset.mem_insert_self _ _)) (not_or.mpr ⟨no _,no _⟩)
  have role : (s b).role c = false := decide_eq_false (no b)
  rw [role] at ha
  exact ⟨a,by rw [← ha]; simp [atEnd,invol c _]⟩

/-- The smaller of the two distances cannot decrease along an internal
edge. Both roots are covered, so at that root the chosen edge must be
the reserved one. -/
theorem reserve (c : Palette n) (τ : Second ℕ) (p : EdgeField n)
    (d : X n → ℕ) (g : X n → Palette n)
    (nonneg : ∀ x, 0 ≤ div p x) (closer : ∀ x, div p x = 0 → d (turn (g x) x) < d x)
    (small : ∀ a, p c (head c a (againstFirst τ a)) ≤ 0) :
    ∃ a, let y := head c a (againstFirst τ a)
         p c y = 0 ∧ g (turn c y) = c := by
  obtain ⟨x,I,hs,no,hi,he⟩ := alternating c τ
  let t := fun b => p c (turn c (x b))
  have nt (b) : t b ≤ 0 := by
    obtain ⟨a,ha⟩ := he b
    unfold t
    rw [← ha]
    exact small a
  let q := fun b => ∑ i ∈ I b, p i (x b)
  have bal (b) : div p (x b) = t b + q (!b) - q b := by
    unfold div q t
    rw [(hs b).1,(hs b).2,Finset.sum_insert (no _)]
    congr 2
    exact Finset.sum_congr rfl fun i h => congrArg (p i) (hi b i (.inr h))
  have h (b) : div p (x b) = 0 ∧ t b = 0 := by
    have a := bal b
    have e := bal (!b)
    rw [Bool.not_not] at e
    have := nt b
    have := nt (!b)
    have := nonneg (x b)
    have := nonneg (x (!b))
    omega
  obtain ⟨b,hb⟩ : ∃ b, d (x b) ≤ d (x (!b)) := by
    rcases le_total (d (x false)) (d (x true)) with hl|hl
    · exact ⟨false,hl⟩
    · exact ⟨true,hl⟩
  obtain ⟨a,ha⟩ := he b
  refine ⟨a,?_⟩
  dsimp only
  rw [ha,invol c _]
  refine ⟨(h b).2,?_⟩
  have lt := closer _ (h b).1
  by_contra ne
  have ac : (star (x b)).has (g (x b)) := by
    by_contra bad
    rw [absent bad] at lt
    exact lt_irrefl _ lt
  rw [Star.has,(hs b).1,(hs b).2,Finset.mem_insert,or_iff_right ne] at ac
  rw [hi b _ ac] at lt
  exact (not_lt_of_ge hb) lt

end Paper7.TreeGame.Network
