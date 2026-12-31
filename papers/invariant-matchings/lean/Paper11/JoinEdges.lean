import Paper11.StageThree

/-!
# Paper 11: the edges at each vertex of the joined forest (Section 8.1)

The named edges of the three stages form one system. We list the names that are present at a vertex of each kind, and write the sum of a load at a vertex as the
sum over these names.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-- The names of all edges. -/
abbrev NN (p : Par) := (N1 p ⊕ Bool) ⊕ N3 p

theorem sum_N1 {p : Par} (g : N1 p → ℕ) : ∑ n, g n = (∑ i, ∑ c, g (.old i c)) + (∑ i, g (.term i) + ∑ i, g (.rj i)) + (∑ b, g (.ss b) + ∑ b, g (.kk b)) := by
  rw [← (N1.equiv p).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

theorem sum_N3 {p : Par} (g : N3 p → ℕ) : ∑ n, g n = (∑ i, ∑ j, g (.rj i j)) + (∑ j, g (.ss j) + ∑ j, g (.kk j)) + ((∑ i, g (.rs i) + ∑ i, g (.ks i)) + g .al) := by
  rw [← (N3.equiv p).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rfl

namespace Frame

variable {p : Par} (S : Frame p)

/-- The edges of stage 3 as a system. -/
noncomputable def Join.sys3 {S : Frame p} (J : S.Join) : Sys (N3 p) S.Y := ⟨fun n => S.A3 n ∪ S.B3 n, J.map, fun n => (J.swap n).isInv⟩

/-- **All edges of the joined forest.** -/
noncomputable def Join.sys {S : Frame p} (J : S.Join) : Sys (NN p) S.Y := (S.one.sum J.two.sys).sum J.sys3

theorem Join.forest' {S : Frame p} (J : S.Join) : J.sys.Forest := J.forest

theorem Join.top {S : Frame p} (J : S.Join) : J.sys.Top :=
  (S.top_one.sum J.two.top).sum ⟨fun n => (S.isClopen_A3 n).union (S.isClopen_B3 n), fun n => (J.swap n).cont⟩

/-! ### The names at a vertex -/

variable {S} (J : S.Join)

theorem Join.act2_old {i e : Bool} {q : (p.kind i).H × S.B.P} : S.old i q ∉ J.two.sys.act e := by
  rintro (⟨z, -, h⟩ | ⟨z, -, h⟩) <;> cases congrArg Sigma.fst h

theorem Join.act2_xx {i s e : Bool} {z : p.Th i × S.B.P} : S.xx i s z ∈ J.two.sys.act e ↔ i = e ∧ s = e := by
  constructor
  · rintro (⟨z, -, h⟩ | ⟨z, -, h⟩)
    · cases congrArg Sigma.fst h
    · have h1 : Pc.xx e e = Pc.xx i s := congrArg Sigma.fst h
      cases h1; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Or.inr ⟨z, mem_univ _, rfl⟩

theorem Join.act2_ss {s e : Bool} {u : SSpace S.B (p.Qu false)} : S.ss s u ∈ J.two.sys.act e ↔ s = !e ∧ u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e) := by
  constructor
  · rintro (⟨u', hu, h⟩ | ⟨z, -, h⟩)
    · have h1 : Pc.ss (!e) = Pc.ss s := congrArg Sigma.fst h
      cases h1; exact ⟨rfl, (S.emb_ss _).inj h ▸ hu⟩
    · cases congrArg Sigma.fst h
  · rintro ⟨rfl, hu⟩
    exact Or.inl ⟨u, hu, rfl⟩

theorem Join.act2_kk {s e : Bool} {q : Fin (S.L + 1) × S.B.P} : S.kk s q ∉ J.two.sys.act e := by
  rintro (⟨z, -, h⟩ | ⟨z, -, h⟩) <;> cases congrArg Sigma.fst h

theorem Join.act3_old {i : Bool} {q : (p.kind i).H × S.B.P} {n : N3 p} : S.old i q ∉ J.sys3.act n := by
  match n with
  | .rj _ _ => rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
  | .ss _ => rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
  | .kk _ => rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
  | .rs _ => rintro (⟨z, h⟩ | ⟨z, -, h⟩) <;> cases congrArg Sigma.fst h
  | .ks _ => rintro (⟨z, -, h⟩ | ⟨z, -, h⟩) <;> cases congrArg Sigma.fst h
  | .al => rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h

theorem Join.act3_xx {i s : Bool} {z : p.Th i × S.B.P} {n : N3 p} : S.xx i s z ∈ J.sys3.act n ↔ (∃ j, n = .rj i j) ∨ (n = .rs i ∧ s = !i) ∨ (n = .al ∧ s = i) := by
  match n with
  | .rj i' j =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩)
      · have h1 : Pc.xx i' (!i') = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inl ⟨j, rfl⟩
      · have h1 : Pc.xx i' i' = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inl ⟨j, rfl⟩
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · cases h
        by_cases hs : s = i
        · subst hs; exact Or.inr ⟨z, rfl⟩
        · obtain rfl : s = !i := Bool.eq_not.2 hs
          exact Or.inl ⟨z, rfl⟩
      · cases h
      · cases h
  | .ss _ =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h
  | .kk _ =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h
  | .rs i' =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, -, h⟩)
      · have h1 : Pc.xx i' (!i') = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, rfl⟩ | ⟨h, -⟩)
      · cases h
      · cases h; exact Or.inl ⟨z, rfl⟩
      · cases h
  | .ks _ =>
    constructor
    · rintro (⟨z, -, h⟩ | ⟨z, -, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h
  | .al =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩)
      · have h1 : Pc.xx false false = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · have h1 : Pc.xx true true = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨-, rfl⟩)
      · cases h
      · cases h
      · cases s
        · exact Or.inl ⟨z, rfl⟩
        · exact Or.inr ⟨z, rfl⟩

theorem Join.act3_ss {s : Bool} {u : SSpace S.B (p.Qu false)} {n : N3 p} : S.ss s u ∈ J.sys3.act n ↔
    (∃ j, n = .ss j) ∨ (n = .rs s ∧ u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec s)) ∨ (n = .ks s ∧ u ∈ SSpace.over S.B (p.Qu false) 2) := by
  match n with
  | .rj _ _ =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h
  | .ss j =>
    refine ⟨fun _ => Or.inl ⟨j, rfl⟩, fun _ => ?_⟩
    cases s
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  | .kk _ =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h
  | .rs i =>
    constructor
    · rintro (⟨z, h⟩ | ⟨u', hu, h⟩)
      · cases congrArg Sigma.fst h
      · have h1 : Pc.ss i = Pc.ss s := congrArg Sigma.fst h
        cases h1; exact Or.inr (Or.inl ⟨rfl, (S.emb_ss _).inj h ▸ hu⟩)
    · rintro (⟨j', h⟩ | ⟨h, hu⟩ | ⟨h, -⟩)
      · cases h
      · cases h; exact Or.inr ⟨u, hu, rfl⟩
      · cases h
  | .ks i =>
    constructor
    · rintro (⟨z, -, h⟩ | ⟨u', hu, h⟩)
      · cases congrArg Sigma.fst h
      · have h1 : Pc.ss i = Pc.ss s := congrArg Sigma.fst h
        cases h1; exact Or.inr (Or.inr ⟨rfl, (S.emb_ss _).inj h ▸ hu⟩)
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, hu⟩)
      · cases h
      · cases h
      · cases h; exact Or.inr ⟨u, hu, rfl⟩
  | .al =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h

theorem Join.act3_kk {s : Bool} {q : Fin (S.L + 1) × S.B.P} {n : N3 p} : S.kk s q ∈ J.sys3.act n ↔ (∃ j, n = .kk j) ∨ (n = .ks (!s) ∧ q.1 = 0) := by
  match n with
  | .rj _ _ =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩) <;> cases h
  | .ss _ =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩) <;> cases h
  | .kk j =>
    refine ⟨fun _ => Or.inl ⟨j, rfl⟩, fun _ => ?_⟩
    cases s
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
  | .rs _ =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, -, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩) <;> cases h
  | .ks i =>
    constructor
    · rintro (⟨q', hq, h⟩ | ⟨z, -, h⟩)
      · have h1 : Pc.kk (!i) = Pc.kk s := congrArg Sigma.fst h
        cases h1
        rw [Bool.not_not]
        exact Or.inr ⟨rfl, (S.emb_kk _).inj h ▸ hq⟩
      · cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, hq⟩)
      · cases h
      · cases h
        refine Or.inl ⟨q, hq, ?_⟩
        rw [Bool.not_not]
  | .al =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨j', h⟩ | ⟨h, -⟩) <;> cases h

/-! ### Sums at a vertex -/

theorem sum_zero {ι : Type*} [Fintype ι] {g : ι → ℕ} (h : ∀ i, g i = 0) : ∑ i, g i = 0 := Finset.sum_eq_zero fun i _ => h i

theorem sum_NN (g : NN p → ℕ) : ∑ n, g n = (∑ n, g (.inl (.inl n)) + ∑ e, g (.inl (.inr e))) + ∑ n, g (.inr n) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

/-- The sum at an old vertex: the old edges and the edge at a terminal. -/
theorem Join.sum_at_old {i : Bool} {q : (p.kind i).H × S.B.P} {g : NN p → ℕ} (hg : ∀ n, S.old i q ∉ J.sys.act n → g n = 0) :
    ∑ n, g n = ∑ c, g (.inl (.inl (.old i c))) + g (.inl (.inl (.term i))) := by
  have h1 : ∀ n, ¬ ((∃ c, n = .old i c ∧ Kind.forget q.1 ∈ Kind.act c) ∨ (n = .term i ∧ Kind.forget q.1 ∈ (p.kind i).terminals)) → g (.inl (.inl n)) = 0 :=
    fun n h => hg _ fun h' => h (S.act_old.1 h')
  rw [sum_NN, sum_zero (g := fun e => g (.inl (.inr e))) fun e => hg _ J.act2_old, sum_zero (g := fun n => g (.inr n)) fun n => hg _ J.act3_old, sum_N1,
    Fintype.sum_eq_single i fun i' hi => sum_zero fun c => h1 _ (by
      rintro (⟨c', h, -⟩ | ⟨h, -⟩)
      · cases h; exact hi rfl
      · cases h),
    Fintype.sum_eq_single i fun i' hi => h1 _ (by
      rintro (⟨c', h, -⟩ | ⟨h, -⟩)
      · cases h
      · cases h; exact hi rfl),
    sum_zero (g := fun i => g (.inl (.inl (.rj i)))) fun i' => h1 _ (by rintro (⟨c', h, -⟩ | ⟨h, -⟩) <;> cases h),
    sum_zero (g := fun b => g (.inl (.inl (.ss b)))) fun i' => h1 _ (by rintro (⟨c', h, -⟩ | ⟨h, -⟩) <;> cases h),
    sum_zero (g := fun b => g (.inl (.inl (.kk b)))) fun i' => h1 _ (by rintro (⟨c', h, -⟩ | ⟨h, -⟩) <;> cases h)]
  ring

/-- The sum at a vertex of `R`. -/
theorem Join.sum_at_R {i : Bool} {z : p.Th i × S.B.P} {g : NN p → ℕ} (hg : ∀ n, S.xx i (!i) z ∉ J.sys.act n → g n = 0) :
    ∑ n, g n = (g (.inl (.inl (.term i))) + (g (.inl (.inl (.rj i))) + ∑ j, g (.inr (.rj i j)))) + g (.inr (.rs i)) := by
  have h1 : ∀ n, ¬ ((n = N1.term i ∧ (!i) = !i) ∨ n = .rj i) → g (.inl (.inl n)) = 0 := fun n h => hg _ fun h' => h (S.act_xx.1 h')
  have h2 : ∀ e, g (.inl (.inr e)) = 0 := fun e => hg _ fun h => by
    obtain ⟨rfl, h⟩ := J.act2_xx.1 h
    exact Bool.not_ne_self i h
  have h3 : ∀ n, ¬ ((∃ j, n = N3.rj i j) ∨ (n = .rs i ∧ (!i) = !i) ∨ (n = .al ∧ (!i) = i)) → g (.inr n) = 0 := fun n h => hg _ fun h' => h (J.act3_xx.1 h')
  rw [sum_NN, sum_zero h2, sum_N1, sum_N3, sum_zero fun i' => sum_zero fun c => h1 _ (by rintro (⟨h, -⟩ | h) <;> cases h),
    Fintype.sum_eq_single i fun i' hi => h1 _ (by
      rintro (⟨h, -⟩ | h)
      · cases h; exact hi rfl
      · cases h),
    Fintype.sum_eq_single i fun i' hi => h1 _ (by
      rintro (⟨h, -⟩ | h)
      · cases h
      · cases h; exact hi rfl),
    sum_zero (g := fun b => g (.inl (.inl (.ss b)))) fun b => h1 _ (by rintro (⟨h, -⟩ | h) <;> cases h),
    sum_zero (g := fun b => g (.inl (.inl (.kk b)))) fun b => h1 _ (by rintro (⟨h, -⟩ | h) <;> cases h),
    Fintype.sum_eq_single i fun i' hi => sum_zero fun j => h3 _ (by
      rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · cases h; exact hi rfl
      · cases h
      · cases h),
    sum_zero (g := fun j => g (.inr (.ss j))) fun j => h3 _ (by rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h),
    sum_zero (g := fun j => g (.inr (.kk j))) fun j => h3 _ (by rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h),
    Fintype.sum_eq_single i fun i' hi => h3 _ (by
      rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · cases h
      · cases h; exact hi rfl
      · cases h),
    sum_zero (g := fun i => g (.inr (.ks i))) fun j => h3 _ (by rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h), h3 .al (by
      rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · cases h
      · cases h
      · exact Bool.not_ne_self i h)]
  ring

/-- The sum at a vertex of `J`. -/
theorem Join.sum_at_J {i : Bool} {z : p.Th i × S.B.P} {g : NN p → ℕ} (hg : ∀ n, S.xx i i z ∉ J.sys.act n → g n = 0) :
    ∑ n, g n = ((g (.inl (.inl (.rj i))) + ∑ j, g (.inr (.rj i j))) + g (.inl (.inr i))) + g (.inr .al) := by
  have hi' : i ≠ !i := fun h => Bool.not_ne_self i h.symm
  have h1 : ∀ n, ¬ ((n = N1.term i ∧ i = !i) ∨ n = .rj i) → g (.inl (.inl n)) = 0 := fun n h => hg _ fun h' => h (S.act_xx.1 h')
  have h2 : ∀ e, e ≠ i → g (.inl (.inr e)) = 0 := fun e he => hg _ fun h => he (J.act2_xx.1 h).1.symm
  have h3 : ∀ n, ¬ ((∃ j, n = N3.rj i j) ∨ (n = .rs i ∧ i = !i) ∨ (n = .al ∧ i = i)) → g (.inr n) = 0 := fun n h => hg _ fun h' => h (J.act3_xx.1 h')
  rw [sum_NN, Fintype.sum_eq_single i h2, sum_N1, sum_N3, sum_zero fun i' => sum_zero fun c => h1 _ (by rintro (⟨h, -⟩ | h) <;> cases h),
    sum_zero (g := fun i => g (.inl (.inl (.term i)))) fun i' => h1 _ (by
      rintro (⟨-, h⟩ | h)
      · exact hi' h
      · cases h),
    Fintype.sum_eq_single i fun i' hi => h1 _ (by
      rintro (⟨h, -⟩ | h)
      · cases h
      · cases h; exact hi rfl),
    sum_zero (g := fun b => g (.inl (.inl (.ss b)))) fun b => h1 _ (by rintro (⟨h, -⟩ | h) <;> cases h),
    sum_zero (g := fun b => g (.inl (.inl (.kk b)))) fun b => h1 _ (by rintro (⟨h, -⟩ | h) <;> cases h),
    Fintype.sum_eq_single i fun i' hi => sum_zero fun j => h3 _ (by
      rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · cases h; exact hi rfl
      · cases h
      · cases h),
    sum_zero (g := fun j => g (.inr (.ss j))) fun j => h3 _ (by rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h),
    sum_zero (g := fun j => g (.inr (.kk j))) fun j => h3 _ (by rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h),
    sum_zero (g := fun i => g (.inr (.rs i))) fun i' => h3 _ (by
      rintro (⟨j', h⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · cases h
      · exact hi' h
      · cases h),
    sum_zero (g := fun i => g (.inr (.ks i))) fun j => h3 _ (by rintro (⟨j', h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> cases h)]
  ring

/-- The sum at a vertex of `S⁰` or `S¹`. -/
theorem Join.sum_at_S {s : Bool} {u : SSpace S.B (p.Qu false)} {g : NN p → ℕ} (hg : ∀ n, S.ss s u ∉ J.sys.act n → g n = 0) :
    ∑ n, g n = ((∑ b, g (.inl (.inl (.ss b))) + ∑ j, g (.inr (.ss j))) + g (.inl (.inr (!s)))) + (g (.inr (.rs s)) + g (.inr (.ks s))) := by
  have h1 : ∀ n, ¬ (∃ b, n = N1.ss b) → g (.inl (.inl n)) = 0 := fun n h => hg _ fun h' => h (S.act_ss.1 h')
  have h2 : ∀ e, e ≠ !s → g (.inl (.inr e)) = 0 := fun e he => hg _ fun h => he (by rw [(J.act2_ss.1 h).1, Bool.not_not])
  have h3 : ∀ n, ¬ ((∃ j, n = N3.ss j) ∨ n = .rs s ∨ n = .ks s) → g (.inr n) = 0 := fun n h => hg _ fun h' => h (by
    rcases J.act3_ss.1 h' with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  rw [sum_NN, Fintype.sum_eq_single (!s) h2, sum_N1, sum_N3, sum_zero fun i' => sum_zero fun c => h1 _ (by rintro ⟨b, h⟩; cases h),
    sum_zero fun i' => h1 _ (by rintro ⟨b, h⟩; cases h), sum_zero fun i' => h1 _ (by rintro ⟨b, h⟩; cases h),
    sum_zero (g := fun b => g (.inl (.inl (.kk b)))) fun i' => h1 _ (by rintro ⟨b, h⟩; cases h),
    sum_zero fun i' => sum_zero fun j => h3 _ (by rintro (⟨j', h⟩ | h | h) <;> cases h),
    sum_zero (g := fun j => g (.inr (.kk j))) fun j => h3 _ (by rintro (⟨j', h⟩ | h | h) <;> cases h),
    Fintype.sum_eq_single s fun i' hi => h3 _ (by
      rintro (⟨j', h⟩ | h | h)
      · cases h
      · cases h; exact hi rfl
      · cases h),
    Fintype.sum_eq_single s fun i' hi => h3 _ (by
      rintro (⟨j', h⟩ | h | h)
      · cases h
      · cases h
      · cases h; exact hi rfl),
    h3 .al (by rintro (⟨j', h⟩ | h | h) <;> cases h)]
  ring

/-- The sum at a point of a layer. -/
theorem Join.sum_at_K {s : Bool} {q : Fin (S.L + 1) × S.B.P} {g : NN p → ℕ} (hg : ∀ n, S.kk s q ∉ J.sys.act n → g n = 0) :
    ∑ n, g n = (∑ b, g (.inl (.inl (.kk b))) + ∑ j, g (.inr (.kk j))) + g (.inr (.ks (!s))) := by
  have h1 : ∀ n, ¬ (∃ b, n = N1.kk b) → g (.inl (.inl n)) = 0 := fun n h => hg _ fun h' => h (S.act_kk.1 h')
  have h3 : ∀ n, ¬ ((∃ j, n = N3.kk j) ∨ n = .ks (!s)) → g (.inr n) = 0 := fun n h => hg _ fun h' => h (by
    rcases J.act3_kk.1 h' with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h)
  rw [sum_NN, sum_zero (g := fun e => g (.inl (.inr e))) fun e => hg _ J.act2_kk, sum_N1, sum_N3,
    sum_zero fun i' => sum_zero fun c => h1 _ (by rintro ⟨b, h⟩; cases h),
    sum_zero fun i' => h1 _ (by rintro ⟨b, h⟩; cases h), sum_zero fun i' => h1 _ (by rintro ⟨b, h⟩; cases h),
    sum_zero (g := fun b => g (.inl (.inl (.ss b)))) fun i' => h1 _ (by rintro ⟨b, h⟩; cases h),
    sum_zero fun i' => sum_zero fun j => h3 _ (by rintro (⟨j', h⟩ | h) <;> cases h),
    sum_zero (g := fun j => g (.inr (.ss j))) fun j => h3 _ (by rintro (⟨j', h⟩ | h) <;> cases h),
    sum_zero (g := fun i => g (.inr (.rs i))) fun i' => h3 _ (by rintro (⟨j', h⟩ | h) <;> cases h),
    Fintype.sum_eq_single (!s) fun i' hi => h3 _ (by
      rintro (⟨j', h⟩ | h)
      · cases h
      · cases h; exact hi rfl),
    h3 .al (by rintro (⟨j', h⟩ | h) <;> cases h)]
  ring

end Frame

end Paper11
