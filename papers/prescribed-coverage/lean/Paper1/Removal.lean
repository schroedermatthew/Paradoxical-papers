import Paper1.Pairs

/-!
# Paper 1: the removal lemma of Kastner and Lyons (end of Section 7.4)

`removal_lemma` is [KL23, Lemma 3.5] in the form quoted in the paper. At each center one edge is removed.
Each of these edges extends separately to a matching that covers a ball about its center. The count for
large tests is `large_test`, which also serves Theorem C(c). Small tests see only one center, and the matching
chosen there settles them.
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- **An edge that extends to a matching covering a ball** (end of Section 7.4). Some finite matching of
`G ↾ W` covers the ball of radius `r` about `z` and contains the edge from `z` to `q`. -/
def ExtendsOverBall (G : SimpleGraph V) (W : Set V) (r : ℕ) (z q : V) : Prop :=
  ∃ (A : Finset V) (μ : V → V), (∀ x ∈ A, x ∈ W ∧ μ x ∈ A ∧ G.Adj x (μ x) ∧ μ (μ x) = x) ∧
    (∀ x ∈ ball G W {z} r, x ∈ A) ∧ μ z = q

theorem ExtendsOverBall.adj {r : ℕ} {z q : V} (h : ExtendsOverBall G W r z q) :
    q ∈ W ∧ G.Adj z q := by
  obtain ⟨A, μ, hA, hball, rfl⟩ := h
  obtain ⟨_, h1, h2, _⟩ := hA z (hball z (mem_ball_self z r))
  exact ⟨(hA _ h1).1, h2⟩

/-- **The removal lemma** [KL23, Lemma 3.5], in the form quoted at the end of Section 7.4. The graph on `W` is
locally finite and satisfies `T(a, k)`. Let `0 ≤ a' < a` and `r ≥ max(k, 2 / (a - a'))`. The centers in `Y`
have pairwise distances greater than `2 r`, and each center `z` has an edge to `p z` that extends to a
matching covering the ball of radius `r` about `z`. After removing the endpoints of all these edges the graph
satisfies `T(a', r)`. -/
theorem removal_lemma (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {a a' : ℝ} {k r : ℕ}
    (hT : CutoffMargin G W a k) (ha' : 0 ≤ a') (haa : a' < a) (hk : k ≤ r) (hr : 2 / (a - a') ≤ r)
    {Y : Set V} (hYW : Y ⊆ W) (hsep : ∀ z ∈ Y, ∀ z' ∈ Y, z' ∈ ball G W {z} (2 * r) → z' = z)
    {p : V → V} (hp : ∀ z ∈ Y, ExtendsOverBall G W r z (p z)) :
    CutoffMargin G (W \ (Y ∪ p '' Y)) a' r := by
  classical
  have hd : 0 < a - a' := sub_pos.2 haa
  have hr0 : (0 : ℝ) < r := (div_pos two_pos hd).trans_le hr
  have hr1 : 1 ≤ r := by exact_mod_cast hr0
  have hp' : ∀ z ∈ Y, p z ∈ W ∧ G.Adj z (p z) := fun z hz => (hp z hz).adj
  -- the loss `2 / r` is at most `a - a'`
  have hloss : 2 * ((1 : ℕ) : ℝ) / r ≤ a - a' := by
    rw [Nat.cast_one, mul_one, div_le_iff₀ hr0]
    rwa [div_le_iff₀ hd, mul_comm] at hr
  have hbig : ∀ {S : Finset V} {C : Finset (Finset V)}, (∀ x ∈ S, x ∈ W \ (Y ∪ p '' Y)) →
      (∀ c ∈ C, IsOddComp G (W \ (Y ∪ p '' Y)) S c) →
      (G.induce (testSet S C : Set V)).Connected → r ≤ (testSet S C).card →
      a' * (testSet S C).card ≤ (S.card : ℝ) - C.card := by
    intro S C hS hC hconn hF
    have h1 := large_test hlf hT hk hr1 le_rfl (by linarith) hYW hp' (fun z hz E hE =>
      Finset.card_le_one.2 fun x hx y hy => by
        rw [hsep z hz x (hE x hx).1 (hE x hx).2, hsep z hz y (hE y hy).1 (hE y hy).2]) hS hC hconn hF
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans h1
  -- small tests see at most one center
  have hsmall : ∀ {S : Finset V} {C : Finset (Finset V)}, (∀ x ∈ S, x ∈ W \ (Y ∪ p '' Y)) →
      (∀ c ∈ C, IsOddComp G (W \ (Y ∪ p '' Y)) S c) →
      (G.induce (testSet S C : Set V)).Connected → (testSet S C).card < r → C.card ≤ S.card := by
    intro S C hS hC hF hlt
    by_cases hrel : ∃ c ∈ C, ∃ u ∈ c, ∃ d ∈ Y ∪ p '' Y, G.Adj u d
    · obtain ⟨c₀, hc₀, u₀, hu₀, d₀, hd₀, hud⟩ := hrel
      obtain ⟨z₀, hz₀, _, huz⟩ := exists_center hp' ((hC c₀ hc₀).sub u₀ hu₀).1 hd₀ hud
      obtain ⟨A, μ, hA, hball, hμz⟩ := hp z₀ hz₀
      have hz₀A : z₀ ∈ A := hball z₀ (mem_ball_self z₀ r)
      have hF1 : (testSet S C : Set V) ⊆ W := fun x hx => by
        rcases mem_testSet.1 (Finset.mem_coe.1 hx) with h | ⟨c, hc, h⟩
        · exact (hS x h).1
        · exact ((hC c hc).sub x h).1
      have hu₀F : u₀ ∈ testSet S C := mem_testSet.2 (Or.inr ⟨c₀, hc₀, hu₀⟩)
      have hpos : 0 < (testSet S C).card := Finset.card_pos.2 ⟨u₀, hu₀F⟩
      have hnear : ∀ c ∈ C, ∀ u ∈ c, u ∈ ball G W {z₀} (2 + ((testSet S C).card - 1)) :=
        fun c hc u hu => ball_add huz (ball_mono_left hF1 _
          (mem_ball_of_connected hF hu₀F (mem_testSet.2 (Or.inr ⟨c, hc, hu⟩))))
      have huA : ∀ c ∈ C, ∀ u ∈ c, u ∈ A := fun c hc u hu =>
        hball u (ball_mono (by omega) (hnear c hc u hu))
      -- each selected component sends an edge of the matching at `z₀` into the cut
      have hex : ∀ c ∈ C, ∃ u ∈ c, μ u ∈ S := by
        intro c hc
        have h := hC c hc
        obtain ⟨u, hu, huc⟩ : ∃ u ∈ c, μ u ∉ c := by
          by_contra hcon
          have hmem : ∀ u ∈ c, μ u ∈ c := fun u hu => by_contra fun h' => hcon ⟨u, hu, h'⟩
          exact Nat.not_even_iff_odd.2 h.odd (even_card_of_involution hmem
            (fun u hu => ((hA u (huA c hc u hu)).2.2.1).ne')
            fun u hu => (hA u (huA c hc u hu)).2.2.2)
        obtain ⟨_, hμA, hadj, hinv⟩ := hA u (huA c hc u hu)
        have huZ := (h.sub u hu).2
        have hμZ : μ u ∉ Y ∪ p '' Y := by
          intro hZ
          obtain ⟨z₁, hz₁, hd₁, huz₁⟩ := exists_center hp' (h.sub u hu).1 hZ hadj
          have h1 : z₁ = z₀ := hsep z₀ hz₀ z₁ hz₁ (ball_mono (by omega)
            (ball_add (hnear c hc u hu) (ball_symm (hYW hz₁) huz₁)))
          rw [h1] at hd₁
          rcases hd₁ with hd₁ | hd₁
          · exact huZ (Or.inr ⟨z₀, hz₀, by rw [← hμz, ← hd₁, hinv]⟩)
          · have h2 : u = z₀ := by rw [← hinv, hd₁, ← hμz, (hA z₀ hz₀A).2.2.2]
            exact huZ (Or.inl (by rw [h2]; exact hz₀))
        exact ⟨u, hu, (h.closed u hu (μ u) ⟨(hA _ hμA).1, hμZ⟩ hadj).resolve_left huc⟩
      choose f hf hfS using hex
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn (fun c => μ (f c.1 c.2)) (fun c _ => hfS c.1 c.2) ?_
      intro c _ d _ hcd
      have hcd : μ (f c.1 c.2) = μ (f d.1 d.2) := hcd
      have h1 : f c.1 c.2 = f d.1 d.2 := by
        rw [← (hA _ (huA c.1 c.2 _ (hf _ _))).2.2.2, hcd, (hA _ (huA d.1 d.2 _ (hf _ _))).2.2.2]
      exact Subtype.ext ((hC _ c.2).eq_of_mem (hC _ d.2) (hf c.1 c.2)
        (by rw [h1]; exact hf d.1 d.2))
    · -- no removed vertex is next to the test, so it is a test of the old graph
      refine hT.tutte S C (fun x hx => (hS x hx).1) fun c hc => ?_
      have h := hC c hc
      refine ⟨h.odd, fun x hx => (h.sub x hx).1, h.disj, h.conn, fun x hx y hy hxy => ?_⟩
      exact h.closed x hx y ⟨hy, fun hyZ => hrel ⟨c, hc, x, hx, y, hyZ, hxy⟩⟩ hxy
  -- disconnected tests split into connected ones
  intro S C hS hC
  refine ⟨?_, fun hF hr => hbig hS hC hF hr⟩
  have h1 := margin_of_connected (e := 0) (fun S C hS hC hF => by
    rw [zero_mul]
    have hle : C.card ≤ S.card := by
      by_cases hr' : r ≤ (testSet S C).card
      · have h2 := hbig hS hC hF hr'
        have h3 : 0 ≤ a' * ((testSet S C).card : ℝ) := mul_nonneg ha' (Nat.cast_nonneg _)
        have h4 : (C.card : ℝ) ≤ S.card := by linarith
        exact_mod_cast h4
      · exact hsmall hS hC hF (Nat.lt_of_not_le hr')
    have h2 : (C.card : ℝ) ≤ S.card := by exact_mod_cast hle
    linarith) S C hS hC
  rw [zero_mul] at h1
  have h2 : (C.card : ℝ) ≤ S.card := by linarith
  exact_mod_cast h2

end Paper1
