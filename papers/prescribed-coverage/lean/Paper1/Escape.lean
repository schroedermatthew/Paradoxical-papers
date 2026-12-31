import Paper1.Ears

/-!
# Paper 1: arranging the whole pattern into ears

`Settled G W m Q R` records what is known once every vertex of the pattern `Q` outside `R` has been
put into an ear. One step takes the next ear out of `R`. At `R = ∅` this is Lemma 3.3 together with
the removal rule of Section 4.2 and the rays described after Lemma 3.3.
-/

namespace Paper1

variable {V : Type*} [TopologicalSpace V] {G : SimpleGraph V} {W : Set V} {m : V → V}

/-- `X a b` says that a ray may step from `a` to `b` inside the pattern. The last clause says that
any clopen request `B` can be enlarged to clopen sets `A` that are closed against those steps: if the
lift of such a step ends in `A`, then it started in `A`. The enlarged sets are reached from the request by paths
with fewer than `M` steps, and `M` is at most the number of vertices already in ears. A path passes over each of
these vertices at most once. -/
def Settled (G : SimpleGraph V) (W : Set V) (m : V → V) (Q R : Finset V) : Prop :=
  ∃ (X : V → V → Prop) (M : ℕ), M + R.card ≤ Q.card ∧
    (∀ a b, X a b → (a ∈ Q ∧ a ∉ R) ∧ (b ∈ Q ∧ b ∉ R) ∧ G.Adj a b) ∧
    (∀ q ∈ Q, q ∉ R → X q (m q)) ∧
    (∀ v ∈ W, v ∉ R → ∃ ρ, IsRay G m W v ρ ∧ (∀ n, ρ n ∉ R) ∧
      (∀ n, ρ n ∉ Q → ρ (n + 1) ∉ Q) ∧
      ∀ n, ρ n ∈ Q → ρ (n + 1) ∈ Q → X (ρ n) (ρ (n + 1))) ∧
    ∀ (N : ℕ → V → Set V) (lam : V → V → V → V), Lift G W N lam →
      ∀ (j : ℕ) (B : V → Set V), (∀ q ∈ Q, q ∉ R → IsClopen (B q) ∧ B q ⊆ N (j + M) q) →
      ∃ A : V → Set V,
        (∀ q ∈ Q, q ∉ R → IsClopen (A q) ∧ B q ⊆ A q ∧ A q ⊆ N j q ∧
          ∃ r < M, A q ⊆ ball G W (⋃ q, B q) r) ∧
        ∀ a b, X a b → lam b a '' A b ⊆ A a

theorem Settled.start {Q : Finset V}
    (hray : ∀ v ∈ W, v ∉ Q → ∃ ρ, IsRay G m (W \ (Q : Set V)) v ρ) : Settled G W m Q Q := by
  refine ⟨fun _ _ => False, 0, by omega, fun _ _ h => h.elim, fun q h h' => absurd h h', ?_, ?_⟩
  · intro v hv hvQ
    obtain ⟨ρ, hρ⟩ := hray v hv hvQ
    have hn : ∀ n, ρ n ∉ Q := fun n h => (hρ.mem n).2 (Finset.mem_coe.2 h)
    exact ⟨ρ, ⟨hρ.zero, hρ.inj, hρ.partner, fun n => (hρ.mem n).1, hρ.adj⟩, hn,
      fun n _ => hn _, fun n h => absurd h (hn n)⟩
  · intro N lam _ j B _
    exact ⟨B, fun q h h' => absurd h h', fun _ _ h => h.elim⟩

theorem Settled.step {Q R : Finset V} (hm : IsMatchingOn G W m) (hQW : ∀ q ∈ Q, q ∈ W)
    (hRQ : R ⊆ Q) (hRm : ∀ q ∈ R, m q ∈ R) (hray : ∀ v ∈ W, ∃ ρ, IsRay G m W v ρ)
    (hR : R.Nonempty) (h : Settled G W m Q R) :
    ∃ R' ⊂ R, (∀ q ∈ R', m q ∈ R') ∧ Settled G W m Q R' := by
  classical
  obtain ⟨X, M, hM, hX, hXm, hXray, hXA⟩ := h
  obtain ⟨u, hu⟩ := hR
  -- an edge from `u₁` in `R` to `u₀` outside `R`
  obtain ⟨u₁, hu₁, u₀, hu₀R, hu₀W, hadj₀⟩ :
      ∃ u₁ ∈ R, ∃ u₀, u₀ ∉ R ∧ u₀ ∈ W ∧ G.Adj u₁ u₀ := by
    obtain ⟨τ, hτ⟩ := hray u (hQW u (hRQ hu))
    obtain ⟨L, hL, hLR⟩ := hτ.exists_first_exit R
    rcases L with _ | k
    · exact absurd (by rw [hτ.zero]; exact hu) hLR
    · exact ⟨τ k, hL k (Nat.lt_succ_self k), τ (k + 1), hLR, hτ.mem _, hτ.adj k⟩
  -- the ear is the part of a ray from `u₁` before it leaves `R`
  obtain ⟨σ, hσ⟩ := hray u₁ (hQW u₁ (hRQ hu₁))
  obtain ⟨L, hL, hLR⟩ := hσ.exists_first_exit R
  obtain ⟨l, rfl⟩ : ∃ l, L = 2 * l := by
    obtain ⟨l, h | h⟩ := L.even_or_odd'
    · exact ⟨l, h⟩
    · subst h
      exact absurd (by rw [hσ.partner l]; exact hRm _ (hL (2 * l) (by omega))) hLR
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · exact absurd (by rw [Nat.mul_zero, hσ.zero]; exact hu₁) hLR
    · exact h
  have hσW : ∀ n, σ n ∈ W := hσ.mem
  have hσQ : ∀ i < 2 * l, σ i ∈ Q := fun i hi => hRQ (hL i hi)
  have hσm : ∀ i < 2 * l, ∃ i' < 2 * l, m (σ i) = σ i' ∧ (i' = i + 1 ∨ i = i' + 1) := by
    intro i hi
    obtain ⟨a, rfl | rfl⟩ := i.even_or_odd'
    · exact ⟨2 * a + 1, by omega, (hσ.partner a).symm, Or.inl rfl⟩
    · exact ⟨2 * a, by omega, by rw [hσ.partner a, hm.invol _ (hσW _)], Or.inr rfl⟩
  let E : Finset V := (Finset.range (2 * l)).image σ
  have hE : ∀ q, q ∈ E ↔ ∃ i < 2 * l, σ i = q := fun q => by simp [E]
  have hR'm : ∀ q ∈ R \ E, m q ∈ R \ E := by
    intro q hq
    obtain ⟨hqR, hqE⟩ := Finset.mem_sdiff.1 hq
    refine Finset.mem_sdiff.2 ⟨hRm q hqR, fun h => hqE ?_⟩
    obtain ⟨i, hi, hiq⟩ := (hE _).1 h
    obtain ⟨i', hi', h1, _⟩ := hσm i hi
    exact (hE q).2 ⟨i', hi', by rw [← h1, hiq, hm.invol q (hQW q (hRQ hqR))]⟩
  have hss : R \ E ⊂ R := by
    refine ⟨Finset.sdiff_subset, fun h => ?_⟩
    have h0 : σ 0 ∈ R \ E := h (hL 0 (by omega))
    exact (Finset.mem_sdiff.1 h0).2 ((hE _).2 ⟨0, by omega, rfl⟩)
  have hin : ∀ i < 2 * l, σ i ∈ Q ∧ σ i ∉ R \ E := fun i hi =>
    ⟨hσQ i hi, fun h => (Finset.mem_sdiff.1 h).2 ((hE _).2 ⟨i, hi, rfl⟩)⟩
  have hout : ∀ a, a ∉ R → a ∉ R \ E := fun a ha h => ha (Finset.mem_sdiff.1 h).1
  have hadjlast : G.Adj (σ (2 * l - 1)) (σ (2 * l)) := by
    have h := hσ.adj (2 * l - 1)
    rwa [show 2 * l - 1 + 1 = 2 * l by omega] at h
  let X' : V → V → Prop := fun a b => X a b ∨
    (∃ i, i + 1 < 2 * l ∧ ((a = σ i ∧ b = σ (i + 1)) ∨ (a = σ (i + 1) ∧ b = σ i))) ∨
    (a = σ (2 * l - 1) ∧ b = σ (2 * l) ∧ b ∈ Q) ∨ (a = σ 0 ∧ b = u₀ ∧ b ∈ Q)
  have hM' : M + 2 * l + (R \ E).card ≤ Q.card := by
    have hEc : E.card = 2 * l := by
      rw [Finset.card_image_of_injective _ hσ.inj, Finset.card_range]
    have hER : E ⊆ R := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := (hE q).1 hq
      exact hL i hi
    have hRc := Finset.card_sdiff_add_card_eq_card hER
    omega
  refine ⟨R \ E, hss, hR'm, X', M + 2 * l, hM', ?_, ?_, ?_, ?_⟩
  · rintro a b (h | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hb⟩)
    · obtain ⟨h1, h2, h3⟩ := hX a b h
      exact ⟨⟨h1.1, hout _ h1.2⟩, ⟨h2.1, hout _ h2.2⟩, h3⟩
    · exact ⟨hin i (by omega), hin (i + 1) hi, hσ.adj i⟩
    · exact ⟨hin (i + 1) hi, hin i (by omega), (hσ.adj i).symm⟩
    · exact ⟨hin _ (by omega), ⟨hb, hout _ hLR⟩, hadjlast⟩
    · refine ⟨hin 0 (by omega), ⟨hb, hout _ hu₀R⟩, ?_⟩
      rw [hσ.zero]
      exact hadj₀
  · intro q hq hqR'
    by_cases hqR : q ∈ R
    · have hqE : q ∈ E := by
        by_contra h
        exact hqR' (Finset.mem_sdiff.2 ⟨hqR, h⟩)
      obtain ⟨i, hi, rfl⟩ := (hE q).1 hqE
      obtain ⟨i', hi', h1, h2 | h2⟩ := hσm i hi
      · subst h2
        rw [h1]
        exact Or.inr (Or.inl ⟨i, hi', Or.inl ⟨rfl, rfl⟩⟩)
      · subst h2
        rw [h1]
        exact Or.inr (Or.inl ⟨i', hi, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inl (hXm q hq hqR)
  · intro v hv hvR'
    by_cases hvR : v ∈ R
    swap
    · obtain ⟨ρ, h1, h2, h3, h4⟩ := hXray v hv hvR
      exact ⟨ρ, h1, fun n => hout _ (h2 n), h3, fun n h h' => Or.inl (h4 n h h')⟩
    -- a path `s` inside the ear, continued by a ray `ρ` that is already known
    have build : ∀ (s : ℕ → V) (l' : ℕ) (w : V), 0 < l' →
        (∀ n < 2 * l', ∃ i < 2 * l, s n = σ i) →
        (∀ a < 2 * l', ∀ b < 2 * l', s a = s b → a = b) →
        (∀ j < l', s (2 * j + 1) = m (s (2 * j))) →
        (∀ n, n + 1 < 2 * l' → X' (s n) (s (n + 1)) ∧ G.Adj (s n) (s (n + 1))) →
        w ∈ W → w ∉ R → G.Adj (s (2 * l' - 1)) w → (w ∈ Q → X' (s (2 * l' - 1)) w) →
        ∃ ρ, IsRay G m W (s 0) ρ ∧ (∀ n, ρ n ∉ R \ E) ∧ (∀ n, ρ n ∉ Q → ρ (n + 1) ∉ Q) ∧
          ∀ n, ρ n ∈ Q → ρ (n + 1) ∈ Q → X' (ρ n) (ρ (n + 1)) := by
      intro s l' w hl' hs hsinj hsp hsX hwW hwR hjoin hjoinX
      obtain ⟨ρ, h1, h2, h3, h4⟩ := hXray w hwW hwR
      refine ⟨_, IsRay.concat hl' hsinj hsp ?_ (fun n hn => (hsX n hn).2) h1 hjoin ?_, ?_, ?_, ?_⟩
      · intro n hn
        obtain ⟨i, _, h⟩ := hs n hn
        rw [h]
        exact hσW i
      · intro a ha b hab
        obtain ⟨i, hi, h⟩ := hs a ha
        refine h2 b ?_
        rw [← hab, h]
        exact hL i hi
      · intro n
        try dsimp only
        split_ifs with hn
        · obtain ⟨i, hi, h⟩ := hs n hn
          rw [h]
          exact (hin i hi).2
        · exact hout _ (h2 _)
      · intro n
        try dsimp only
        intro hnQ
        by_cases hn : n < 2 * l'
        · rw [if_pos hn] at hnQ
          obtain ⟨i, hi, h⟩ := hs n hn
          rw [h] at hnQ
          exact absurd (hσQ i hi) hnQ
        · rw [if_neg hn] at hnQ
          rw [if_neg (by omega), show n + 1 - 2 * l' = (n - 2 * l') + 1 by omega]
          exact h3 _ hnQ
      · intro n
        try dsimp only
        intro hnQ hnQ'
        rcases lt_trichotomy (n + 1) (2 * l') with hn | hn | hn
        · rw [if_pos (by omega), if_pos hn]
          exact (hsX n hn).1
        · rw [if_neg (by omega), show n + 1 - 2 * l' = 0 by omega, h1.zero] at hnQ'
          rw [if_pos (by omega), if_neg (by omega), show n + 1 - 2 * l' = 0 by omega, h1.zero,
            show n = 2 * l' - 1 by omega]
          exact hjoinX hnQ'
        · rw [if_neg (by omega)] at hnQ
          rw [if_neg (by omega), show n + 1 - 2 * l' = (n - 2 * l') + 1 by omega] at hnQ'
          rw [if_neg (by omega), if_neg (by omega),
            show n + 1 - 2 * l' = (n - 2 * l') + 1 by omega]
          exact Or.inl (h4 _ hnQ hnQ')
    have hvE : v ∈ E := by
      by_contra h
      exact hvR' (Finset.mem_sdiff.2 ⟨hvR, h⟩)
    obtain ⟨i, hi, rfl⟩ := (hE v).1 hvE
    have hfwd : ∀ i, i + 1 < 2 * l → X' (σ i) (σ (i + 1)) := fun i hi =>
      Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
    have hbwd : ∀ i, i + 1 < 2 * l → X' (σ (i + 1)) (σ i) := fun i hi =>
      Or.inr (Or.inl ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩)
    obtain ⟨a, rfl | rfl⟩ := i.even_or_odd'
    · -- towards the end of the ear
      have hend : 2 * a + (2 * (l - a) - 1) = 2 * l - 1 := by omega
      exact build (fun n => σ (2 * a + n)) (l - a) (σ (2 * l)) (by omega)
        (fun n hn => ⟨2 * a + n, by omega, rfl⟩)
        (fun x _ y _ hxy => by have := hσ.inj hxy; omega)
        (fun j _ => by
          change σ (2 * a + (2 * j + 1)) = m (σ (2 * a + 2 * j))
          rw [show 2 * a + (2 * j + 1) = 2 * (a + j) + 1 by ring,
            show 2 * a + 2 * j = 2 * (a + j) by ring]
          exact hσ.partner _)
        (fun n hn => ⟨hfwd (2 * a + n) (by omega), hσ.adj _⟩) (hσW _) hLR
        (by
          change G.Adj (σ (2 * a + (2 * (l - a) - 1))) (σ (2 * l))
          rw [hend]
          exact hadjlast)
        (fun hQ => by
          change X' (σ (2 * a + (2 * (l - a) - 1))) (σ (2 * l))
          rw [hend]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hQ⟩)))
    · -- towards the beginning of the ear
      have hend : 2 * a + 1 - (2 * (a + 1) - 1) = 0 := by omega
      exact build (fun n => σ (2 * a + 1 - n)) (a + 1) u₀ (by omega)
        (fun n hn => ⟨2 * a + 1 - n, by omega, rfl⟩)
        (fun x hx y hy hxy => by have := hσ.inj hxy; omega)
        (fun j hj => by
          change σ (2 * a + 1 - (2 * j + 1)) = m (σ (2 * a + 1 - 2 * j))
          rw [show 2 * a + 1 - (2 * j + 1) = 2 * (a - j) by omega,
            show 2 * a + 1 - 2 * j = 2 * (a - j) + 1 by omega, hσ.partner, hm.invol _ (hσW _)])
        (fun n hn => by
          change X' (σ (2 * a + 1 - n)) (σ (2 * a + 1 - (n + 1))) ∧
            G.Adj (σ (2 * a + 1 - n)) (σ (2 * a + 1 - (n + 1)))
          rw [show 2 * a + 1 - n = (2 * a + 1 - (n + 1)) + 1 by omega]
          exact ⟨hbwd _ (by omega), (hσ.adj _).symm⟩)
        hu₀W hu₀R
        (by
          change G.Adj (σ (2 * a + 1 - (2 * (a + 1) - 1))) u₀
          rw [hend, hσ.zero]
          exact hadj₀)
        (fun hQ => by
          change X' (σ (2 * a + 1 - (2 * (a + 1) - 1))) u₀
          rw [hend]
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hQ⟩)))
  · intro N lam hN j B hB
    obtain ⟨A₀, hA₀, hA₀c⟩ := hXA N lam hN (j + 2 * l) B (fun q hq hqR => by
      have h := hB q hq (hout _ hqR)
      rwa [show j + (M + 2 * l) = j + 2 * l + M by omega] at h)
    -- what an earlier copy asks for at the end of this ear
    have req : ∀ b, b ∈ Q → b ∉ R → ∀ i, G.Adj b (σ i) →
        IsClopen (lam b (σ i) '' A₀ b) ∧ lam b (σ i) '' A₀ b ⊆ N (j + (2 * l - 1)) (σ i) ∧
          lam b (σ i) '' A₀ b ⊆ ball G W (⋃ q, B q) M := by
      intro b hb hbR i hadj
      obtain ⟨h1, _, h3, r, hr, h4⟩ := hA₀ b hb hbR
      obtain ⟨i1, i2, i3⟩ :=
        hN.image (j := j + (2 * l - 1)) (hQW b hb) (hσW i) hadj h1 (h3.trans (hN.mono (by omega) _)) h4
      exact ⟨i1, i2, i3.trans (ball_mono hr)⟩
    let F₀ : ℕ → Set V := fun i => if i = 0 ∧ u₀ ∈ Q then lam u₀ (σ 0) '' A₀ u₀ else ∅
    let F₁ : ℕ → Set V := fun i => if i = 2 * l - 1 ∧ σ (2 * l) ∈ Q then
      lam (σ (2 * l)) (σ (2 * l - 1)) '' A₀ (σ (2 * l)) else ∅
    obtain ⟨Aσ, hAσ, hAσc⟩ := ear_removal hN (⋃ q, B q) (2 * l - 1) j M σ
      (fun i => B (σ i) ∪ (F₀ i ∪ F₁ i)) (fun i _ => hσW i) (fun i _ => hσ.adj i) (by
        intro i hi
        obtain ⟨h1, h2⟩ := hB (σ i) (hσQ i (by omega)) (hin i (by omega)).2
        have h2' : B (σ i) ⊆ N (j + (2 * l - 1)) (σ i) := h2.trans (hN.mono (by omega) _)
        have h3' : B (σ i) ⊆ ball G W (⋃ q, B q) M :=
          Set.Subset.trans (Set.subset_iUnion B (σ i))
            (ball_mono (G := G) (W := W) (P := ⋃ q, B q) (Nat.zero_le M))
        have e1 : IsClopen (F₀ i) ∧ F₀ i ⊆ N (j + (2 * l - 1)) (σ i) ∧
            F₀ i ⊆ ball G W (⋃ q, B q) M := by
          by_cases h : i = 0 ∧ u₀ ∈ Q
          · simp only [F₀, if_pos h]
            obtain ⟨rfl, hQ⟩ := h
            exact req u₀ hQ hu₀R 0 (by rw [hσ.zero]; exact hadj₀.symm)
          · simp only [F₀, if_neg h]
            exact ⟨isClopen_empty, Set.empty_subset _, Set.empty_subset _⟩
        have e2 : IsClopen (F₁ i) ∧ F₁ i ⊆ N (j + (2 * l - 1)) (σ i) ∧
            F₁ i ⊆ ball G W (⋃ q, B q) M := by
          by_cases h : i = 2 * l - 1 ∧ σ (2 * l) ∈ Q
          · simp only [F₁, if_pos h]
            obtain ⟨rfl, hQ⟩ := h
            exact req _ hQ hLR _ hadjlast.symm
          · simp only [F₁, if_neg h]
            exact ⟨isClopen_empty, Set.empty_subset _, Set.empty_subset _⟩
        exact ⟨h1.union (e1.1.union e2.1), Set.union_subset h2' (Set.union_subset e1.2.1 e2.2.1),
          Set.union_subset h3' (Set.union_subset e1.2.2 e2.2.2)⟩)
    let A : V → Set V := fun q =>
      if q ∈ R then {z | ∃ i < 2 * l, σ i = q ∧ z ∈ Aσ i} else A₀ q
    have hAold : ∀ q, q ∉ R → A q = A₀ q := fun q hq => by simp only [A, if_neg hq]
    have hAnew : ∀ i < 2 * l, A (σ i) = Aσ i := by
      intro i hi
      simp only [A, if_pos (hL i hi)]
      ext z
      constructor
      · rintro ⟨i', _, h, hz⟩
        rwa [hσ.inj h] at hz
      · intro hz
        exact ⟨i, hi, rfl, hz⟩
    refine ⟨A, ?_, ?_⟩
    · intro q hq hqR'
      by_cases hqR : q ∈ R
      · have hqE : q ∈ E := by
          by_contra h
          exact hqR' (Finset.mem_sdiff.2 ⟨hqR, h⟩)
        obtain ⟨i, hi, rfl⟩ := (hE q).1 hqE
        rw [hAnew i hi]
        obtain ⟨h1, h2, h3, h4⟩ := hAσ i (by omega)
        exact ⟨h1, Set.subset_union_left.trans h2, h3, M + (2 * l - 1), by omega, h4⟩
      · rw [hAold q hqR]
        obtain ⟨h1, h2, h3, r, hr, h4⟩ := hA₀ q hq hqR
        exact ⟨h1, h2, h3.trans (hN.mono (by omega) _), r, by omega, h4⟩
    · rintro a b (h | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hb⟩)
      · obtain ⟨h1, h2, _⟩ := hX a b h
        rw [hAold a h1.2, hAold b h2.2]
        exact hA₀c a b h
      · rw [hAnew i (by omega), hAnew (i + 1) hi]
        exact (hAσc i (by omega)).1
      · rw [hAnew i (by omega), hAnew (i + 1) hi]
        exact (hAσc i (by omega)).2
      · rw [hAold _ hLR, hAnew (2 * l - 1) (by omega)]
        refine Set.Subset.trans ?_ (hAσ (2 * l - 1) (by omega)).2.1
        intro z hz
        refine Or.inr (Or.inr ?_)
        simp only [F₁, if_pos (And.intro rfl hb)]
        exact hz
      · rw [hAnew 0 (by omega), hAold _ hu₀R]
        refine Set.Subset.trans ?_ (hAσ 0 (by omega)).2.1
        intro z hz
        refine Or.inr (Or.inl ?_)
        simp only [F₀, if_pos (And.intro rfl hb)]
        exact hz

/-- **Lemma 3.3 and Section 4.2.** Every vertex of the pattern can be put into an ear. -/
theorem escape {Q : Finset V} (hm : IsMatchingOn G W m) (hQW : ∀ q ∈ Q, q ∈ W)
    (hQm : ∀ q ∈ Q, m q ∈ Q) (hray : ∀ v ∈ W, ∃ ρ, IsRay G m W v ρ)
    (hray' : ∀ v ∈ W, v ∉ Q → ∃ ρ, IsRay G m (W \ (Q : Set V)) v ρ) : Settled G W m Q ∅ := by
  have key : ∀ (n : ℕ) (R : Finset V), R.card ≤ n → R ⊆ Q → (∀ q ∈ R, m q ∈ R) →
      Settled G W m Q R → Settled G W m Q ∅ := by
    intro n
    induction n with
    | zero =>
      intro R hn _ _ h
      rwa [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at h
    | succ n ih =>
      intro R hn hRQ hRm h
      rcases R.eq_empty_or_nonempty with rfl | hR
      · exact h
      · obtain ⟨R', hss, hR'm, h'⟩ := h.step hm hQW hRQ hRm hray hR
        exact ih R' (by have := Finset.card_lt_card hss; omega) (hss.1.trans hRQ) hR'm h'
  exact key Q.card Q le_rfl Finset.Subset.rfl hQm (Settled.start hray')

end Paper1
