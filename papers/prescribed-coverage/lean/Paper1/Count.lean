import Paper1.Escape

/-!
# Paper 1: surviving rays and how much of a cut lies near the removal (Sections 4.3 and 4.4)
-/

namespace Paper1

variable {V : Type*} [TopologicalSpace V] {G : SimpleGraph V} {W : Set V} {m : V → V}

theorem ball_finite (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {P : Set V} (hP : P.Finite)
    (hPW : P ⊆ W) : ∀ r, (ball G W P r).Finite ∧ ball G W P r ⊆ W := by
  intro r
  induction r with
  | zero => exact ⟨hP, hPW⟩
  | succ r ih =>
    have h : {z | z ∈ W ∧ ∃ y ∈ ball G W P r, G.Adj y z} ⊆
        ⋃ y ∈ ball G W P r, {b | b ∈ W ∧ G.Adj y b} := by
      rintro z ⟨hz, y, hy, hyz⟩
      exact Set.mem_biUnion hy ⟨hz, hyz⟩
    refine ⟨ih.1.union ((ih.1.biUnion fun y hy => hlf y (ih.2 hy)).subset h), ?_⟩
    exact Set.union_subset ih.2 fun z hz => hz.1

/-- The lift of the path `ρ` that starts at `u`. -/
def liftPath (lam : V → V → V → V) (ρ : ℕ → V) (u : V) : ℕ → V
  | 0 => u
  | n + 1 => lam (ρ n) (ρ (n + 1)) (liftPath lam ρ u n)

section

variable {N : ℕ → V → Set V} {lam : V → V → V → V} {ρ : ℕ → V} {v u u' : V} {j : ℕ}

theorem Lift.path_mem (hN : Lift G W N lam) (hρ : IsRay G m W v ρ) (hu : u ∈ N j v) :
    ∀ n ≤ j, liftPath lam ρ u n ∈ N (j - n) (ρ n) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [hρ.zero]
    exact hu
  | succ n ih =>
    intro hn
    have h := ih (by omega)
    rw [show j - n = (j - (n + 1)) + 1 by omega] at h
    exact hN.step _ _ _ _ (hρ.mem n) (hρ.mem (n + 1)) (hρ.adj n) h

theorem Lift.path_adj (hN : Lift G W N lam) (hρ : IsRay G m W v ρ) (hu : u ∈ N j v) :
    ∀ n < j, G.Adj (liftPath lam ρ u n) (liftPath lam ρ u (n + 1)) := fun n hn =>
  hN.adj _ _ _ (hρ.mem n) (hρ.mem _) (hρ.adj n)
    (hN.mono (show 1 ≤ j - n by omega) _ (hN.path_mem hρ hu n (by omega)))

theorem Lift.path_back (hN : Lift G W N lam) (hρ : IsRay G m W v ρ) (hu : u ∈ N j v) :
    ∀ n < j, lam (ρ (n + 1)) (ρ n) (liftPath lam ρ u (n + 1)) = liftPath lam ρ u n := fun n hn =>
  hN.back _ _ _ (hρ.mem n) (hρ.mem _) (hρ.adj n)
    (hN.mono (show 1 ≤ j - n by omega) _ (hN.path_mem hρ hu n (by omega)))

/-- **Disjointness over one vertex.** Lifts of one ray from different points never meet. -/
theorem Lift.path_inj (hN : Lift G W N lam) (hρ : IsRay G m W v ρ) (hu : u ∈ N j v)
    (hu' : u' ∈ N j v) : ∀ n ≤ j, ∀ n' ≤ j, liftPath lam ρ u n = liftPath lam ρ u' n' →
      n = n' ∧ u = u' := by
  intro n hn n' hn' h
  have h1 := hN.mono (Nat.zero_le _) _ (hN.path_mem hρ hu n hn)
  have h2 := hN.mono (Nat.zero_le _) _ (hN.path_mem hρ hu' n' hn')
  rw [h] at h1
  have hnn : n = n' := hρ.inj (hN.disj _ _ _ h1 h2)
  subst hnn
  refine ⟨rfl, ?_⟩
  clear h1 h2 hn'
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ih (by omega) ?_
    rw [← hN.path_back hρ hu n (by omega), h, hN.path_back hρ hu' n (by omega)]

theorem Lift.path_ball (hN : Lift G W N lam) (hρ : IsRay G m W v ρ) (hu : u ∈ N j v) {T : Set V}
    {r : ℕ} (hr : u ∈ ball G W T r) : ∀ n ≤ j, liftPath lam ρ u n ∈ ball G W T (r + n) := by
  intro n
  induction n with
  | zero => intro _; exact hr
  | succ n ih =>
    intro hn
    exact ball_succ_of_adj (ih (by omega)) (hN.sub _ _ (hN.path_mem hρ hu (n + 1) hn))
      (hN.path_adj hρ hu n (by omega))

end

/-- The situation after removing the copies `A q`, `q ∈ Q`, of a finite pattern. -/
structure Removed (G : SimpleGraph V) (W : Set V) (m : V → V) (Q : Finset V) (ray : V → ℕ → V)
    (k : ℕ) (N : ℕ → V → Set V) (lam : V → V → V → V) (A : V → Set V) : Prop where
  isLift : Lift G W N lam
  inW : ∀ q ∈ Q, q ∈ W
  deep : ∀ q ∈ Q, A q ⊆ N k q
  rays : ∀ v ∈ W, IsRay G m W v (ray v)
  tail : ∀ v ∈ W, ∀ n, ray v n ∉ Q → ray v (n + 1) ∉ Q
  closed : ∀ v ∈ W, ∀ n, ray v n ∈ Q → ray v (n + 1) ∈ Q →
    lam (ray v (n + 1)) (ray v n) '' A (ray v (n + 1)) ⊆ A (ray v n)

/-- The set `Z` of removed vertices. -/
def gone (Q : Finset V) (A : V → Set V) : Set V := {z | ∃ q ∈ Q, z ∈ A q}

section

variable {Q : Finset V} {ray : V → ℕ → V} {k : ℕ} {N : ℕ → V → Set V} {lam : V → V → V → V}
  {A : V → Set V}

/-- **Survival** (Section 4.3). A lifted ray that starts outside `Z` never enters `Z`. -/
theorem Removed.survive (H : Removed G W m Q ray k N lam A) {v u : V} {j : ℕ} (hv : v ∈ W)
    (hu : u ∈ N j v) (huZ : u ∉ gone Q A) :
    ∀ n ≤ j, liftPath lam (ray v) u n ∉ gone Q A := by
  intro n
  induction n with
  | zero => intro _; exact huZ
  | succ n ih =>
    intro hn hbad
    have hprev := ih (by omega)
    obtain ⟨q, hq, hqA⟩ := hbad
    have h1 := H.isLift.mono (Nat.zero_le _) _ (H.isLift.path_mem (H.rays v hv) hu (n + 1) hn)
    have h2 := H.isLift.mono (Nat.zero_le _) _ (H.deep q hq hqA)
    have hqe : q = ray v (n + 1) := H.isLift.disj _ _ _ h2 h1
    subst hqe
    have hnQ : ray v n ∈ Q := by
      by_contra h
      exact H.tail v hv n h hq
    refine hprev ⟨ray v n, hnQ, ?_⟩
    rw [← H.isLift.path_back (H.rays v hv) hu n (by omega)]
    exact H.closed v hv n hnQ hq ⟨_, hqA, rfl⟩

/-- A point near `Z` lies over a point equally near the pattern. -/
theorem Removed.over (H : Removed G W m Q ray k N lam A) : ∀ s ≤ k, ∀ u ∈ ball G W (gone Q A) s,
    ∃ y ∈ ball G W (Q : Set V) s, y ∈ W ∧ u ∈ N (k - s) y := by
  intro s
  induction s with
  | zero =>
    rintro _ u ⟨q, hq, hu⟩
    exact ⟨q, Finset.mem_coe.2 hq, H.inW q hq, H.deep q hq hu⟩
  | succ s ih =>
    rintro hs u (hu | ⟨huW, u', hu', hadj⟩)
    · obtain ⟨y, hy, hyW, hyN⟩ := ih (by omega) u hu
      exact ⟨y, Or.inl hy, hyW, H.isLift.mono (by omega) _ hyN⟩
    · obtain ⟨y, hy, hyW, hyN⟩ := ih (by omega) u' hu'
      rw [show k - s = (k - (s + 1)) + 1 by omega] at hyN
      obtain ⟨b, hbW, hyb, hb⟩ := H.isLift.surj _ y u' u hyW hyN huW hadj
      exact ⟨b, ball_succ_of_adj hy hbW hyb, hbW, hb⟩

theorem ray_ball {v : V} {ρ : ℕ → V} (hρ : IsRay G m W v ρ) {T : Set V} {r : ℕ}
    (hv : v ∈ ball G W T r) : ∀ n, ρ n ∈ ball G W T (r + n) := by
  intro n
  induction n with
  | zero => rw [hρ.zero]; exact hv
  | succ n ih => exact ball_succ_of_adj ih (hρ.mem _) (hρ.adj n)

/-- **Section 4.4.** Suppose a test `S, C` after the removal has the vertices `F₁` next to `Z`. Then
many vertices of `S` lie over a single vertex `w` near the pattern. -/
theorem Removed.many_hits (H : Removed G W m Q ray k N lam A) {S : Finset V}
    {C : Finset (Finset V)} (hC : ∀ c ∈ C, IsOddComp G (W \ gone Q A) S c) {F F₁ B₁ : Finset V}
    (hF : ∀ u, u ∈ F ↔ u ∈ S ∨ ∃ c ∈ C, u ∈ c) (hFW : ∀ u ∈ F, u ∈ W \ gone Q A)
    (hF₁ : ∀ u ∈ F₁, u ∈ F ∧ u ∈ ball G W (gone Q A) 1) (hne : F₁.Nonempty)
    (hB₁ : ∀ y, y ∈ ball G W (Q : Set V) 1 → y ∈ B₁) (hB₁' : ∀ y ∈ B₁, y ∈ ball G W (Q : Set V) 1)
    (hB₁W : ∀ y ∈ B₁, y ∈ W) {l : ℕ} (hl : l + 1 ≤ k) :
    ∃ w ∈ W, w ∈ ball G W (Q : Set V) (l + 1) ∧ ∃ X ⊆ S,
      (∀ u ∈ X, u ∈ ball G W (gone Q A) (l + 1) ∧ u ∈ N 0 w) ∧
      (l + 1) * F₁.card ≤ B₁.card * (F.card + (l + 1) * ((l + 1) * X.card)) := by
  classical
  have hN := H.isLift
  have hover : ∀ u ∈ F₁, ∃ y ∈ B₁, u ∈ N (k - 1) y := fun u hu => by
    obtain ⟨y, hy, _, hyN⟩ := H.over 1 (by omega) u (hF₁ u hu).2
    exact ⟨y, hB₁ y hy, hyN⟩
  -- the most frequent projection `v`
  let fib : V → Finset V := fun y => F₁.filter (fun u => u ∈ N (k - 1) y)
  have hBne : B₁.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨y, hy, _⟩ := hover u hu
    exact ⟨y, hy⟩
  obtain ⟨v, hvB, hvmax⟩ := Finset.exists_max_image B₁ (fun y => (fib y).card) hBne
  have hvW : v ∈ W := hB₁W v hvB
  have hcount1 : F₁.card ≤ B₁.card * (fib v).card := by
    have h1 : F₁ ⊆ B₁.biUnion fib := fun u hu => by
      obtain ⟨y, hy, hyN⟩ := hover u hu
      exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨hu, hyN⟩⟩
    calc F₁.card ≤ (B₁.biUnion fib).card := Finset.card_le_card h1
      _ ≤ B₁.card * (fib v).card := Finset.card_biUnion_le_card_mul _ _ _ hvmax
  have hρ := H.rays v hvW
  have hfib : ∀ u ∈ fib v, u ∈ F₁ ∧ u ∈ N (k - 1) v := fun u hu => Finset.mem_filter.1 hu
  let p : V → ℕ → V := fun u n => liftPath lam (ray v) u n
  have hpW : ∀ u ∈ fib v, ∀ n ≤ l, p u n ∈ W \ gone Q A := fun u hu n hn => by
    obtain ⟨h1, h2⟩ := hfib u hu
    exact ⟨hN.sub _ _ (hN.path_mem hρ h2 n (by omega)),
      H.survive hvW h2 (hFW u (hF₁ u h1).1).2 n (by omega)⟩
  -- paths that miss `S`
  let Mi := (fib v).filter (fun u => ∀ n ≤ l, p u n ∉ S)
  have hMi : (l + 1) * Mi.card ≤ F.card := by
    have hinc : ∀ u ∈ Mi, ∀ n ≤ l, p u n ∈ F := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      obtain ⟨h1, h2⟩ := hfib u hu1
      have hu0 : u ∉ S := hu2 0 (Nat.zero_le _)
      obtain ⟨c, hc, huc⟩ := ((hF u).1 (hF₁ u h1).1).resolve_left hu0
      have hall : ∀ n ≤ l, p u n ∈ c := by
        intro n
        induction n with
        | zero => intro _; exact huc
        | succ n ih =>
          intro hn
          exact ((hC c hc).closed _ (ih (by omega)) _ (hpW u hu1 (n + 1) hn)
            (hN.path_adj hρ h2 n (by omega))).resolve_right (hu2 (n + 1) hn)
      exact fun n hn => (hF _).2 (Or.inr ⟨c, hc, hall n hn⟩)
    have h1 : (Mi ×ˢ Finset.range (l + 1)).card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun x => p x.1 x.2) ?_ ?_
      · rintro ⟨u, n⟩ hx
        obtain ⟨hu, hn⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
        exact Finset.mem_coe.2 (hinc u hu n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))
      · rintro ⟨u, n⟩ hx ⟨u', n'⟩ hx' h
        obtain ⟨hu, hn⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
        obtain ⟨hu', hn'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx')
        have hn1 := Finset.mem_range.1 hn
        have hn2 := Finset.mem_range.1 hn'
        obtain ⟨h3, h4⟩ := hN.path_inj hρ (hfib u (Finset.mem_filter.1 hu).1).2
          (hfib u' (Finset.mem_filter.1 hu').1).2 n (by dsimp only at hn1; omega) n'
          (by dsimp only at hn2; omega) h
        rw [h3, h4]
    rwa [Finset.card_product, Finset.card_range, Nat.mul_comm] at h1
  -- paths that hit `S`, sorted by the step at which they do
  let Hi : ℕ → Finset V := fun n => (fib v).filter (fun u => p u n ∈ S)
  obtain ⟨n₀, hn₀, hmax₀⟩ := Finset.exists_max_image (Finset.range (l + 1))
    (fun n => (Hi n).card) ⟨0, Finset.mem_range.2 (Nat.succ_pos l)⟩
  have hn₀l : n₀ ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn₀)
  have hHi : (fib v).card ≤ Mi.card + (l + 1) * (Hi n₀).card := by
    have h1 : fib v ⊆ Mi ∪ (Finset.range (l + 1)).biUnion Hi := fun u hu => by
      by_cases h : ∀ n ≤ l, p u n ∉ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · have h' : ∃ n, n ≤ l ∧ p u n ∈ S := by
          by_contra hcon
          exact h fun n hn hS => hcon ⟨n, hn, hS⟩
        obtain ⟨n, hn, hS⟩ := h'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hn), Finset.mem_filter.2 ⟨hu, hS⟩⟩)
    calc (fib v).card ≤ _ := Finset.card_le_card h1
      _ ≤ Mi.card + ((Finset.range (l + 1)).biUnion Hi).card := Finset.card_union_le _ _
      _ ≤ Mi.card + (l + 1) * (Hi n₀).card := by
        have h2 := Finset.card_biUnion_le_card_mul (Finset.range (l + 1)) Hi _ hmax₀
        rw [Finset.card_range] at h2
        omega
  have hHfib : ∀ u ∈ Hi n₀, u ∈ fib v ∧ p u n₀ ∈ S := fun u hu => Finset.mem_filter.1 hu
  refine ⟨ray v n₀, hρ.mem _, ?_, (Hi n₀).image (fun u => p u n₀), ?_, ?_, ?_⟩
  · exact ball_mono (by omega) (ray_ball hρ (hB₁' v hvB) n₀)
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact (hHfib u hu).2
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := hfib u (hHfib u hu).1
    exact ⟨ball_mono (by omega) (hN.path_ball hρ h2 (hF₁ u h1).2 n₀ (by omega)),
      hN.mono (Nat.zero_le _) _ (hN.path_mem hρ h2 n₀ (by omega))⟩
  · have hXcard : ((Hi n₀).image (fun u => p u n₀)).card = (Hi n₀).card := by
      refine Finset.card_image_of_injOn ?_
      intro u hu u' hu' h
      exact (hN.path_inj hρ (hfib u (hHfib u (Finset.mem_coe.1 hu)).1).2
        (hfib u' (hHfib u' (Finset.mem_coe.1 hu')).1).2 n₀ (by omega) n₀ (by omega) h).2
    rw [hXcard]
    calc (l + 1) * F₁.card ≤ (l + 1) * (B₁.card * (fib v).card) := Nat.mul_le_mul_left _ hcount1
      _ = B₁.card * ((l + 1) * (fib v).card) := by ring
      _ ≤ B₁.card * (F.card + (l + 1) * ((l + 1) * (Hi n₀).card)) := by
        refine Nat.mul_le_mul_left _ ?_
        calc (l + 1) * (fib v).card ≤ (l + 1) * (Mi.card + (l + 1) * (Hi n₀).card) :=
              Nat.mul_le_mul_left _ hHi
          _ = (l + 1) * Mi.card + (l + 1) * ((l + 1) * (Hi n₀).card) := by ring
          _ ≤ _ := Nat.add_le_add_right hMi _

end

end Paper1
