import Paper1.Local

/-!
# Paper 1: the ears of Lemma 3.3

The proof of Lemma 4.1 uses the ears in the form of `escape`, together with the rays and the rule for
removing copies. Here the list of ears is written down as in the paper. The printed statement is `lemma33` in
`Paper1/Statements.lean`.
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {m : V → V}

/-- **An ear** (Lemma 3.3): a path `u₁, …, u_{2l}` without repeated vertices, where `u_{2j}` is the
partner of `u_{2j-1}`. The list starts with index zero. -/
structure IsEar (G : SimpleGraph V) (m : V → V) (p : List V) : Prop where
  ne_nil : p ≠ []
  nodup : p.Nodup
  path : p.IsChain G.Adj
  even : Even p.length
  partner : ∀ (j : ℕ) (h : 2 * j + 1 < p.length), p[2 * j + 1] = m (p[2 * j]'(by omega))

/-- **The list of ears in Lemma 3.3.** The ears partition `Q`. The first vertex of each ear has a
neighbor `u`, and the last one a neighbor `u'`, that lie outside `Q` or in earlier ears. The two may
coincide. They are not in the ear itself, because the ears are disjoint. -/
structure IsEarDecomposition (G : SimpleGraph V) (m : V → V) (Q : Finset V) (E : List (List V)) :
    Prop where
  ear : ∀ c ∈ E, IsEar G m c
  nodup : E.flatten.Nodup
  mem : ∀ v, v ∈ E.flatten ↔ v ∈ Q
  ends : ∀ E₁ c E₂, E = E₁ ++ c :: E₂ → ∀ hc : c ≠ [],
    (∃ u, G.Adj (c.head hc) u ∧ (u ∉ Q ∨ u ∈ E₁.flatten)) ∧
    ∃ u', G.Adj (c.getLast hc) u' ∧ (u' ∉ Q ∨ u' ∈ E₁.flatten)

/-- **The proof of Lemma 3.3 (ears)**, for a matching given by its partner function `m`. The graph is locally
finite and has a positive Tutte margin, and `Q` is a finite set of whole pairs. The graph need not be connected,
since every vertex is the start of an infinite alternating ray. The set `Q` may also be empty. -/
theorem exists_earDecomposition (hlf : ∀ v, {w | G.Adj v w}.Finite) {e : ℝ} (he : 0 < e)
    (hT : TutteMargin G Set.univ e) (hm : IsMatchingOn G Set.univ m) {Q : Finset V}
    (hQm : ∀ q ∈ Q, m q ∈ Q) : ∃ E, IsEarDecomposition G m Q E := by
  classical
  have hray : ∀ v, ∃ ρ, IsRay G m Set.univ v ρ := fun v =>
    exists_rays he hT (fun a _ => (hlf a).subset fun _ h => h.2) hm v (Set.mem_univ v)
  have key : ∀ (n : ℕ) (R : Finset V), R.card ≤ n → (∀ q ∈ R, m q ∈ R) →
      ∃ E, IsEarDecomposition G m R E := by
    intro n
    induction n with
    | zero =>
      intro R hn _
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)]
      exact ⟨[], by simp, by simp, by simp, fun E₁ c E₂ h => by simp at h⟩
    | succ n ih =>
      intro R hn hRm
      rcases R.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
      · exact ih ∅ (Nat.zero_le n) hRm
      -- an edge from `u₁` in `R` to `u₀` outside `R`
      obtain ⟨u₁, hu₁, u₀, hu₀, hadj₀⟩ : ∃ u₁ ∈ R, ∃ u₀, u₀ ∉ R ∧ G.Adj u₁ u₀ := by
        obtain ⟨τ, hτ⟩ := hray q
        obtain ⟨L, hL, hLR⟩ := hτ.exists_first_exit R
        rcases L with _ | k
        · exact absurd (by rw [hτ.zero]; exact hq) hLR
        · exact ⟨τ k, hL k (Nat.lt_succ_self k), τ (k + 1), hLR, hτ.adj k⟩
      -- the ear is the part of a ray from `u₁` before it leaves `R`
      obtain ⟨ρ, hρ⟩ := hray u₁
      obtain ⟨L, hL, hLR⟩ := hρ.exists_first_exit R
      have hL0 : 0 < L := by
        rcases L with _ | k
        · exact absurd (by rw [hρ.zero]; exact hu₁) hLR
        · exact Nat.succ_pos k
      obtain ⟨l, rfl⟩ : ∃ l, L = 2 * l := by
        rcases Nat.even_or_odd' L with ⟨l, h | h⟩
        · exact ⟨l, h⟩
        · refine absurd ?_ hLR
          rw [h, hρ.partner l]
          exact hRm _ (hL _ (by omega))
      let p : List V := (List.range (2 * l)).map ρ
      have hlen : p.length = 2 * l := by simp [p]
      have hget : ∀ (i : ℕ) (h : i < p.length), p[i] = ρ i := fun i h => by simp [p]
      have hmem : ∀ v, v ∈ p ↔ ∃ i < 2 * l, ρ i = v := fun v => by simp [p]
      have hne : p ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
        omega
      have hcR : ∀ v ∈ p, v ∈ R := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := (hmem v).1 hv
        exact hL i hi
      have hear : IsEar G m p := by
        refine ⟨hne, List.nodup_range.map hρ.inj, ?_, ⟨l, by omega⟩, fun j h => ?_⟩
        · refine List.isChain_iff_getElem.2 fun i hi => ?_
          rw [hget, hget]
          exact hρ.adj i
        · rw [hget, hget]
          exact hρ.partner j
      -- the rest consists of whole pairs again
      let R' : Finset V := R.filter fun v => v ∉ p
      have hR' : ∀ v, v ∈ R' ↔ v ∈ R ∧ v ∉ p := fun v => Finset.mem_filter
      have hR'm : ∀ v ∈ R', m v ∈ R' := by
        intro v hv
        obtain ⟨hvR, hvc⟩ := (hR' v).1 hv
        refine (hR' _).2 ⟨hRm v hvR, fun h => hvc ?_⟩
        obtain ⟨i, hi, hiv⟩ := (hmem _).1 h
        have h1 : v = m (ρ i) := by rw [hiv, hm.invol v (Set.mem_univ v)]
        rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · exact (hmem v).2 ⟨2 * j + 1, by omega, by rw [hρ.partner j, ← h1]⟩
        · refine (hmem v).2 ⟨2 * j, by omega, ?_⟩
          rw [h1, hρ.partner j, hm.invol _ (Set.mem_univ _)]
      have hcard : R'.card ≤ n := by
        have h1 : u₁ ∈ p := (hmem _).2 ⟨0, hL0, hρ.zero⟩
        have h2 : R'.card < R.card := Finset.card_lt_card
          ⟨Finset.filter_subset _ _, fun h => ((hR' u₁).1 (h hu₁)).2 h1⟩
        omega
      obtain ⟨E, hE⟩ := ih R' hcard hR'm
      refine ⟨p :: E, ?_, ?_, fun v => ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hear
        · exact hE.ear d hd
      · rw [List.flatten_cons, List.nodup_append]
        refine ⟨hear.nodup, hE.nodup, fun a ha b hb hab => ?_⟩
        subst hab
        exact ((hR' a).1 ((hE.mem a).1 hb)).2 ha
      · rw [List.flatten_cons, List.mem_append, hE.mem, hR']
        constructor
        · rintro (h | h)
          · exact hcR v h
          · exact h.1
        · intro h
          by_cases hv : v ∈ p
          · exact Or.inl hv
          · exact Or.inr ⟨h, hv⟩
      · intro E₁ d E₂ h hd
        rcases E₁ with _ | ⟨a, E₁⟩
        · -- the new ear
          obtain ⟨rfl, _⟩ := List.cons.inj h
          have h1 : p.head hd = u₁ := by
            rw [List.head_eq_getElem, hget, hρ.zero]
          have h2 : p.getLast hd = ρ (2 * l - 1) := by
            rw [List.getLast_eq_getElem, hget, hlen]
          refine ⟨⟨u₀, by rw [h1]; exact hadj₀, Or.inl hu₀⟩, ρ (2 * l), ?_, Or.inl hLR⟩
          rw [h2]
          have h3 := hρ.adj (2 * l - 1)
          rwa [show 2 * l - 1 + 1 = 2 * l by omega] at h3
        · -- a later ear: its neighbors may lie in the new one
          obtain ⟨rfl, h'⟩ := List.cons.inj h
          have hconv : ∀ u, (u ∉ R' ∨ u ∈ E₁.flatten) → u ∉ R ∨ u ∈ (p :: E₁).flatten := by
            intro u hu
            rw [List.flatten_cons, List.mem_append]
            rcases hu with hu | hu
            · by_cases huR : u ∈ R
              · by_cases huc : u ∈ p
                · exact Or.inr (Or.inl huc)
                · exact absurd ((hR' u).2 ⟨huR, huc⟩) hu
              · exact Or.inl huR
            · exact Or.inr (Or.inr hu)
          obtain ⟨⟨u, h1, h2⟩, u', h3, h4⟩ := hE.ends E₁ d E₂ h' hd
          exact ⟨⟨u, h1, hconv u h2⟩, u', h3, hconv u' h4⟩
  exact key Q.card Q le_rfl hQm

end Paper1
