import Paper11.Degrees

/-!
# Paper 11: the components of the joined forest are dense (Section 8.2)

A closed nonempty set that is invariant under all edges contains a point of the first layer on side 0, because every old vertex reaches a terminal and every other
vertex reaches the layers in a few steps. The identity and the step make the layers minimal, so the set contains all layers. Going back it contains everything.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-- Every vertex below the level of the terminals has an edge to the next level. -/
theorem Par.exists_forward {p : Par} {i : Bool} (x : (p.kind i).T) (hx : (Par.level x).1 < 2 * p.m) :
    ∃ c : (p.kind i).Col, (Par.level ((p.spec i).fullTurn c x)).1 = (Par.level x).1 + 1 := by
  have h1 := Par.rootStar_mem x
  have h2 : 0 < (fwdColors (Par.rootStar x)).card := by
    have hd := p.three_le
    by_cases h0 : (Par.level x).1 = 0
    · rw [(h1.2.1 h0).1]; omega
    · rw [(h1.2.2.1 (Nat.pos_of_ne_zero h0) hx).2]; exact Nat.one_pos
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h2
  obtain ⟨l, v, h3, h4⟩ := (Finset.mem_filter.1 hc).2
  -- the edge is present, and its other end has the level `l`
  have h5 : ((p.spec i).bareStarAt x.1.1 RWord.nil).2 c = Sum.inr (l, v) := h3
  simp only [TreeSpec.bareStarAt, RWord.neighbor_nil] at h5
  by_cases hact : (x.1.1 (RWord.single c)).1 = true
  · simp only [hact, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h5
    refine ⟨c, ?_⟩
    have h7 : (((p.spec i).fullTurn c x).1.1 RWord.nil).2.1 = (x.1.1 (RWord.single c)).2.1 := by
      rw [(p.spec i).fullTurn_val_of_active c hact]
      simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.step_nil]
    have h8 : Par.level ((p.spec i).fullTurn c x) = l := h7.trans h5.1
    rw [h8]; exact h4
  · simp [hact] at h5

/-- **From every unmarked tree a walk along old edges leads to a terminal.** -/
theorem Par.exists_walk {p : Par} {i : Bool} (x : (p.kind i).T) : ∃ w, (p.kind i).sys.go w x ∈ (p.kind i).terminals := by
  have h : ∀ k (x : (p.kind i).T), 2 * p.m - (Par.level x).1 ≤ k → ∃ w, (p.kind i).sys.go w x ∈ (p.kind i).terminals := fun k => by
    induction k with
    | zero => exact fun x hx => ⟨[], Par.mem_terminals.2 (by have h1 := (Par.level x).2; change (Par.level x).1 = _; omega)⟩
    | succ k ih =>
      intro x hx
      by_cases h1 : (Par.level x).1 < 2 * p.m
      · obtain ⟨c, h2⟩ := Par.exists_forward x h1
        obtain ⟨w, h3⟩ := ih ((p.spec i).fullTurn c x) (by omega)
        exact ⟨c :: w, h3⟩
      · exact ⟨[], Par.mem_terminals.2 (by have h2 := (Par.level x).2; change (Par.level x).1 = _; omega)⟩
  exact h _ x le_rfl

theorem Kind.forget_go {d : ℕ} {K : Kind d} (w : List K.Col) (q : K.H) : Kind.forget (K.old.go w q) = K.sys.go w (Kind.forget q) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    rw [Sys.go_cons, Sys.go_cons, ih]
    exact congrArg _ (Kind.forget_turnFun c q)

namespace Frame

variable {p : Par} (S : Frame p)

/-- **The step on the layers is minimal** (Section 9.2). -/
theorem turnK_minimal {A : Set (Fin (S.L + 1) × S.B.P)} (hA : IsClosed A) (hne : A.Nonempty) (h : ∀ q ∈ A, S.turnK q ∈ A) (h' : ∀ q ∈ A, S.turnK.symm q ∈ A) :
    A = univ := by
  have hit : ∀ n, ∀ q ∈ A, S.turnK^[n] q ∈ A := fun n => by
    induction n with
    | zero => exact fun q hq => hq
    | succ n ih => exact fun q hq => by rw [iterate_succ_apply]; exact ih _ (h q hq)
  have hit' : ∀ n q, S.turnK^[n] q ∈ A → q ∈ A := fun n => by
    induction n with
    | zero => exact fun q hq => hq
    | succ n ih =>
      intro q hq
      rw [iterate_succ_apply] at hq
      have h1 := h' _ (ih _ hq)
      rwa [Homeomorph.symm_apply_apply] at h1
  -- the points of the layer 0
  let C : Set S.B.P := {x | (0, x) ∈ A}
  have hC : IsClosed C := hA.preimage (Continuous.prodMk_right _)
  have h1 : C.Nonempty := by
    obtain ⟨⟨l, x⟩, hx⟩ := hne
    refine ⟨x, hit' l.1 _ ?_⟩
    rw [S.turnK_iterate l.1 (Nat.le_of_lt_succ l.2)]; exact hx
  have h2 : C = univ := by
    refine S.B.minimal C hC h1 (fun x hx => ?_) fun x hx => ?_
    · have h3 := hit (S.L + 1) _ hx
      rwa [turnK_round] at h3
    · refine hit' (S.L + 1) _ ?_
      rw [turnK_round, Homeomorph.apply_symm_apply]; exact hx
  refine eq_univ_of_forall fun ⟨l, x⟩ => ?_
  have h3 : (0, x) ∈ A := (Set.ext_iff.1 h2 x).2 (mem_univ x)
  have h4 := hit l.1 _ h3
  rwa [S.turnK_iterate l.1 (Nat.le_of_lt_succ l.2)] at h4

variable {S} (J : S.Join)

theorem A2_of_not {u : D} (h0 : u ∉ D.A 0) (h1 : u ∉ D.A 1) : u ∈ D.A 2 := by
  have h : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2 := by decide
  rcases h (D.kind u) with h | h | h
  · exact absurd h h0
  · exact absurd h h1
  · exact h

/-- **Section 8.2.** A closed nonempty set that is invariant under all edges is everything. -/
theorem Join.minimal_aux {A : Set S.Y} (hA : IsClosed A) (hne : A.Nonempty) (hinv : ∀ n, ∀ y ∈ A, y ∈ J.sys.act n → J.sys.t n y ∈ A) : A = univ := by
  have h1 : ∀ n y, y ∈ A → J.sys.t n y ∈ A := fun n y hy => by
    by_cases h : y ∈ J.sys.act n
    · exact hinv n y hy h
    · rw [(J.sys.inv n).off y h]; exact hy
  have h2 : ∀ n y, J.sys.t n y ∈ A → y ∈ A := fun n y hy => by
    have h := h1 n _ hy
    rwa [Sys.t_t] at h
  -- the edges, one by one
  have hold : ∀ {i : Bool} (c : (p.kind i).Col) (q : (p.kind i).H) (x : S.B.P), S.old i (Kind.turnFun c q, x) ∈ A ↔ S.old i (q, x) ∈ A := fun {i} c q x => by
    rw [← S.one_old i c q x]; exact ⟨h2 (.inl (.inl (.old i c))) _, h1 (.inl (.inl (.old i c))) _⟩
  have hterm : ∀ {i : Bool} (z : p.Th i × S.B.P), S.old i (z.1.1, z.2) ∈ A ↔ S.xx i (!i) z ∈ A := fun {i} z => by
    rw [← S.one_term i z.1 z.2]; exact ⟨h1 (.inl (.inl (.term i))) _, h2 (.inl (.inl (.term i))) _⟩
  have hrj : ∀ {i : Bool} (z : p.Th i × S.B.P), S.xx i (!i) z ∈ A ↔ S.xx i i z ∈ A := fun {i} z => by
    rw [← S.one_rj i z]; exact ⟨h1 (.inl (.inl (.rj i))) _, h2 (.inl (.inl (.rj i))) _⟩
  have hid : ∀ u : SSpace S.B (p.Qu false), S.ss false u ∈ A ↔ S.ss true u ∈ A := fun u => by
    have h := S.one_ss false u
    rw [show S.turnS false u = u from rfl] at h
    rw [← h]; exact ⟨h1 (.inl (.inl (.ss false))) _, h2 (.inl (.inl (.ss false))) _⟩
  have hstep : ∀ u : SSpace S.B (p.Qu false), S.ss false u ∈ A ↔ S.ss true (SSpace.step S.B (p.Qu false) u) ∈ A := fun u => by
    have h := S.one_ss true u
    rw [show S.turnS true u = SSpace.step S.B (p.Qu false) u from rfl] at h
    rw [← h]; exact ⟨h1 (.inl (.inl (.ss true))) _, h2 (.inl (.inl (.ss true))) _⟩
  have hkid : ∀ q : Fin (S.L + 1) × S.B.P, S.kk false q ∈ A ↔ S.kk true q ∈ A := fun q => by
    have h := S.one_kk false q
    rw [show S.stepK false q = q from rfl] at h
    rw [← h]; exact ⟨h1 (.inl (.inl (.kk false))) _, h2 (.inl (.inl (.kk false))) _⟩
  have hkstep : ∀ q : Fin (S.L + 1) × S.B.P, S.kk false q ∈ A ↔ S.kk true (S.turnK q) ∈ A := fun q => by
    have h := S.one_kk true q
    rw [show S.stepK true q = S.turnK q from rfl] at h
    rw [← h]; exact ⟨h1 (.inl (.inl (.kk true))) _, h2 (.inl (.inl (.kk true))) _⟩
  -- the point of `S` over `A₀ ∪ A₁` steps to a point over `A₂`
  have hA2 : ∀ u : SSpace S.B (p.Qu false), u.1.1 ∉ D.A 2 → SSpace.step S.B (p.Qu false) u ∈ SSpace.over S.B (p.Qu false) 2 := fun u hu => by
    refine SSpace.mem_over.2 ?_
    by_cases h0 : u.1.1 ∈ D.A 0
    · exact D.shift_A_zero h0
    · exact D.shift_A_one (by_contra fun h => hu (A2_of_not h0 h))
  -- the maps between the layer 0 and the part over `A₂`
  have hks : ∀ i : Bool, ∀ u ∈ SSpace.over S.B (p.Qu false) 2, ∃ x, (S.ss i u ∈ A ↔ S.kk (!i) (0, x) ∈ A) := fun i u hu => by
    obtain ⟨⟨l, x⟩, hl, h⟩ := (J.swap (.ks i)).right (S.ss i u) ⟨u, hu, rfl⟩
    obtain rfl : l = 0 := hl
    refine ⟨x, ?_⟩
    rw [h]; exact ⟨h1 (.inr (.ks i)) _, h2 (.inr (.ks i)) _⟩
  -- a point of the layers on side 0
  have hS : ∀ s u, S.ss s u ∈ A → ∃ q, S.kk false q ∈ A := fun s u hu => by
    have hu0 : S.ss false u ∈ A := by
      cases s
      · exact hu
      · exact (hid u).2 hu
    by_cases h : u.1.1 ∈ D.A 2
    · obtain ⟨x, hx⟩ := hks false u (SSpace.mem_over.2 h)
      exact ⟨(0, x), (hkid _).2 (hx.1 hu0)⟩
    · obtain ⟨x, hx⟩ := hks true _ (hA2 u h)
      exact ⟨(0, x), hx.1 ((hstep u).1 hu0)⟩
  have hR : ∀ i z, S.xx i (!i) z ∈ A → ∃ q, S.kk false q ∈ A := fun i z hz => by
    obtain ⟨u, -, h⟩ := (J.swap (.rs i)).left (S.xx i (!i) z) ⟨z, rfl⟩
    exact hS i u (h ▸ h1 (.inr (.rs i)) _ hz)
  have hgo : ∀ {i : Bool} (w : List (p.kind i).Col) (q : (p.kind i).H) (x : S.B.P), S.old i ((p.kind i).old.go w q, x) ∈ A ↔ S.old i (q, x) ∈ A := fun {i} w => by
    induction w with
    | nil => exact fun _ _ => Iff.rfl
    | cons c w ih => exact fun q x => (ih _ x).trans (hold c q x)
  have hreach : ∀ {i : Bool} (q : (p.kind i).H), ∃ w, Kind.forget ((p.kind i).old.go w q) ∈ (p.kind i).terminals := fun {i} q => by
    obtain ⟨w, hw⟩ := Par.exists_walk (Kind.forget q)
    exact ⟨w, by rw [Kind.forget_go]; exact hw⟩
  have hK0 : ∃ q, S.kk false q ∈ A := by
    obtain ⟨y, hy⟩ := hne
    rcases S.cases_Y y with ⟨i, ⟨q, x⟩, rfl⟩ | ⟨i, s, z, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, q, rfl⟩
    · obtain ⟨w, hw⟩ := hreach q
      exact hR i _ ((hterm (⟨_, hw⟩, x)).1 ((hgo w q x).2 hy))
    · by_cases hs : s = i
      · subst hs; exact hR s z ((hrj z).2 hy)
      · obtain rfl : s = !i := Bool.eq_not.2 hs
        exact hR i z hy
    · exact hS s u hy
    · cases s
      · exact ⟨q, hy⟩
      · exact ⟨q, (hkid q).2 hy⟩
  -- all layers
  have hK : ∀ s q, S.kk s q ∈ A := by
    have h3 : S.kk false ⁻¹' A = univ := by
      refine S.turnK_minimal (hA.preimage (S.emb_kk false).cont) hK0 (fun q hq => (hkid _).2 ((hkstep q).1 hq)) fun q hq => ?_
      have h4 := (hkstep (S.turnK.symm q)).2
      rw [Homeomorph.apply_symm_apply] at h4
      exact h4 ((hkid q).1 hq)
    have h4 : ∀ q, S.kk false q ∈ A := fun q => (Set.ext_iff.1 h3 q).2 (mem_univ q)
    intro s q
    cases s
    · exact h4 q
    · exact (hkid q).1 (h4 q)
  -- and back
  have hS2 : ∀ s u, S.ss s u ∈ A := by
    have h3 : ∀ i, ∀ u ∈ SSpace.over S.B (p.Qu false) 2, S.ss i u ∈ A := fun i u hu => by
      obtain ⟨x, hx⟩ := hks i u hu
      exact hx.2 (hK _ _)
    have h4 : ∀ u, S.ss false u ∈ A := fun u => by
      by_cases h : u.1.1 ∈ D.A 2
      · exact h3 false u (SSpace.mem_over.2 h)
      · exact (hstep u).2 (h3 true _ (hA2 u h))
    intro s u
    cases s
    · exact h4 u
    · exact (hid u).1 (h4 u)
  have hR2 : ∀ i z, S.xx i (!i) z ∈ A := fun i z => by
    obtain ⟨u, -, h⟩ := (J.swap (.rs i)).left (S.xx i (!i) z) ⟨z, rfl⟩
    refine h2 (.inr (.rs i)) _ ?_
    change J.map (.rs i) _ ∈ A
    rw [← h]; exact hS2 i u
  refine eq_univ_of_forall fun y => ?_
  rcases S.cases_Y y with ⟨i, ⟨q, x⟩, rfl⟩ | ⟨i, s, z, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, q, rfl⟩
  · obtain ⟨w, hw⟩ := hreach q
    exact (hgo w q x).1 ((hterm (⟨_, hw⟩, x)).2 (hR2 i _))
  · by_cases hs : s = i
    · subst hs; exact (hrj z).1 (hR2 s z)
    · obtain rfl : s = !i := Bool.eq_not.2 hs
      exact hR2 i z
  · exact hS2 s u
  · exact hK s q

/-- **Section 8.2.** Every component is dense. -/
theorem Join.minimal : J.graph.Minimal := J.paint.minimal J.top J.forest' fun _ hA hne hinv => J.minimal_aux hA hne hinv

end Frame

end Paper11
