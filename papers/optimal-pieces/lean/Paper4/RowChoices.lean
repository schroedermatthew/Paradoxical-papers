import Paper4.MarkLimit
import Paper4.Lemma9

/-!
# Paper 4: from the row data to the conditions of Lemma 9 (Section 11.6)

Row `i` has the identity and two motions. An edge of forced choices joins a target with exactly one more source to this source, so
walks of forced choices become walks of arrows, and a target whose only source is itself is a mark. We work with a set `Z` and an
injective equivariant map `π` into the space. In this way we treat the real balls and the rational ball together.
-/

namespace Paper4

open scoped Classical

section Degree

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] [Fintype ι] {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ} {q : J × Z}

theorem one_le_deg {i : ι} (hi : row i = q.1) (h : (s i)⁻¹ • q.2 ∈ S) : 1 ≤ deg S row s q :=
  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h⟩⟩

theorem deg_le_card {F : Finset ι} (h : ∀ i, row i = q.1 → (s i)⁻¹ • q.2 ∈ S → i ∈ F) : deg S row s q ≤ F.card :=
  Finset.card_le_card fun i hi => h i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2

/-- A mark has only one label with a source. -/
theorem IsMark.label_unique (hq : IsMark S T row s q) {i i' : ι} (hi : row i = q.1) (h : (s i)⁻¹ • q.2 ∈ S) (hi' : row i' = q.1)
    (h' : (s i')⁻¹ • q.2 ∈ S) : i = i' := by
  obtain ⟨i₀, h3⟩ := Finset.card_eq_one.1 hq.2
  have key : ∀ i, row i = q.1 → (s i)⁻¹ • q.2 ∈ S → i = i₀ := fun i hi h =>
    Finset.mem_singleton.1 (h3 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h⟩)
  exact (key i hi h).trans (key i' hi' h').symm

end Degree

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- What the construction needs from the data. -/
structure RowData.Good (D : RowData m) (S : Set 𝔼) (W : ℕ) (G : Set (FreeGroup (Fin m × Bool))) : Prop where
  walk : ∀ x c b f, ¬D.Walk S W x c b f
  ends : ∀ l x c b f i j, D.Walk S l x c b f → D.Marked S i (x 0) → D.Marked S j (x l) → l = 0 ∧ i = j
  words : ∀ i y, D.Marked S i y → ∀ g ∈ G, ∀ g' ∈ G, FreeGroup.lift D.move g y = FreeGroup.lift D.move g' y → g = g'
  marks : ∀ i y, D.Marked S i y → ∀ (w : Fin 3 → FreeGroup (Fin m × Bool)) (j : Fin 3 → Fin m),
    (∀ a, w a ∈ G ∧ D.Marked S (j a) (FreeGroup.lift D.move (w a) y)) → ¬Function.Injective fun a => (w a, j a)

section Labels

variable {J : Type*}

/-- The labels: the identity `none` and the motions `some b` in each row. -/
abbrev OptLabel (J : Type*) := J × Option Bool

/-- The label of the identity. -/
def idLabel (j : J) : OptLabel J := (j, none)

/-- The letter of a label. -/
def letterOf (i : OptLabel J) : FreeGroup (J × Bool) := i.2.elim 1 fun b => FreeGroup.of (i.1, b)

/-- Words in the labels give words in the letters. -/
def toLetters : FreeGroup (OptLabel J) →* FreeGroup (J × Bool) := FreeGroup.lift letterOf

/-- Words in the letters give words in the labels. -/
def ofLetters : FreeGroup (J × Bool) →* FreeGroup (OptLabel J) := FreeGroup.map fun a => (a.1, some a.2)

theorem ofLetters_lab (i : OptLabel J) : ofLetters (toLetters (lab Prod.fst idLabel i)) = lab Prod.fst idLabel i := by
  obtain ⟨j, _ | b⟩ := i
  · simp [lab, idLabel]
  · simp [lab, idLabel, toLetters, ofLetters, letterOf]

theorem ofLetters_toLetters (k : ℕ) : ∀ g ∈ wordBall (Prod.fst : OptLabel J → J) idLabel k, ofLetters (toLetters g) = g := by
  induction k with
  | zero =>
    rintro g (rfl : g = 1)
    simp
  | succ k ih =>
    rintro g (hg | ⟨h, hh, i, rfl | rfl⟩)
    · exact ih g hg
    · rw [map_mul, map_mul, ih h hh, ofLetters_lab]
    · rw [map_mul, map_mul, map_inv, map_inv, ih h hh, ofLetters_lab]

end Labels

/-- The labels of the rows in dimension three. -/
abbrev RowLabel (m : ℕ) := OptLabel (Fin m)

theorem finite_wordBall {ι J : Type*} [Finite ι] {row : ι → J} {idl : J → ι} (k : ℕ) : (wordBall row idl k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton _
  | succ k ih =>
    refine ih.union (((ih.image2 (fun h i => lab row idl i * h) Set.finite_univ).union
      (ih.image2 (fun h i => (lab row idl i)⁻¹ * h) Set.finite_univ)).subset ?_)
    rintro g ⟨h, hh, i, rfl | rfl⟩
    · exact Or.inl ⟨h, hh, i, Set.mem_univ _, rfl⟩
    · exact Or.inr ⟨h, hh, i, Set.mem_univ _, rfl⟩

variable {Γ Z : Type*} [Group Γ] [MulAction Γ Z] {D : RowData m} {π : Z → 𝔼} {s : RowLabel m → Γ} {S : Set 𝔼}

/-- The labels act on `Z` as the motions of the data act on the space. -/
structure Carries (D : RowData m) (π : Z → 𝔼) (s : RowLabel m → Γ) : Prop where
  inj : Function.Injective π
  idl : ∀ j, s (j, none) = 1
  move : ∀ j b x, π (s (j, some b) • x) = D.move (j, b) (π x)

theorem Carries.back (h : Carries D π s) (j : Fin m) (b : Bool) (y : Z) : D.move (j, b) (π ((s (j, some b))⁻¹ • y)) = π y := by
  rw [← h.move, smul_inv_smul]

theorem Carries.eq_back (h : Carries D π s) {j : Fin m} {b : Bool} {y : Z} {w : 𝔼} (hw : D.act j b w = π y) :
    w = π ((s (j, some b))⁻¹ • y) := (D.move (j, b)).injective (Eq.trans hw (h.back j b y).symm)

theorem Carries.word (h : Carries D π s) (g : FreeGroup (RowLabel m)) :
    ∀ x, π (FreeGroup.lift s g • x) = FreeGroup.lift D.move (toLetters g) (π x) := by
  have key : ∀ (i : RowLabel m) (x : Z), π (s i • x) = FreeGroup.lift D.move (letterOf i) (π x) := by
    rintro ⟨j, _ | b⟩ x
    · rw [h.idl, one_smul]
      simp [letterOf]
    · rw [h.move]
      simp [letterOf]
  induction g using FreeGroup.induction_on with
  | one =>
    intro x
    simp
  | of i =>
    intro x
    simpa [toLetters] using key i x
  | inv_of i _ =>
    intro x
    have h1 := key i ((s i)⁻¹ • x)
    rw [smul_inv_smul] at h1
    simp only [map_inv, FreeGroup.lift_apply_of, toLetters]
    rw [h1]
    exact ((FreeGroup.lift D.move (letterOf i)).symm_apply_apply _).symm
  | mul v w hv hw =>
    intro x
    rw [map_mul, mul_smul, hv, hw, map_mul, map_mul]
    rfl

/-- A step between forced choices is an arrow. The target of the step is the start if the first label is the identity, and the end
if the second label is the identity. -/
theorem Carries.step (h : Carries D π s) {a b : RowLabel m} {x x' : Z}
    (hc : ChoiceStep (π ⁻¹' S) (fun _ : Fin m => π ⁻¹' S) Prod.fst s a b x x') :
    (∃ β, a = (a.1, none) ∧ b = (a.1, some β) ∧ D.Arrow S a.1 β (π x) (π x')) ∨
      ∃ β, b = (a.1, none) ∧ a = (a.1, some β) ∧ D.Arrow S a.1 β (π x') (π x) := by
  obtain ⟨i, a₂⟩ := a
  obtain ⟨i', b₂⟩ := b
  obtain rfl : i' = i := hc.row_eq
  have h2 : ∀ z : Z, s (i', none) • z = z := fun z => by rw [h.idl, one_smul]
  have h1 := hc.only (i', none) rfl (by
    rw [h.idl, inv_one, one_smul]
    exact hc.target)
  rcases h1 with h1 | h1
  · obtain rfl : none = a₂ := (Prod.mk.inj h1).2
    rcases b₂ with _ | β
    · exact absurd rfl hc.ne
    have h3 := hc.eq
    rw [h2] at h3
    refine Or.inl ⟨β, rfl, rfl, ?_, hc.mem, hc.mem', fun w hw hwS => ?_⟩
    · change D.move (i', β) (π x') = π x
      rw [← h.move, h3]
    · rw [h.eq_back hw] at hwS
      rcases hc.only (i', some !β) rfl (by rw [h2]; exact hwS) with h5 | h5
      · exact absurd (Prod.mk.inj h5).2 (by simp)
      · exact absurd (Prod.mk.inj h5).2 (by simp)
  · obtain rfl : none = b₂ := (Prod.mk.inj h1).2
    rcases a₂ with _ | β
    · exact absurd rfl hc.ne
    have h3 := hc.eq
    rw [h2] at h3
    refine Or.inr ⟨β, rfl, rfl, ?_, hc.mem', hc.mem, fun w hw hwS => ?_⟩
    · change D.move (i', β) (π x) = π x'
      rw [← h.move, h3]
    · rw [h.eq_back hw, h3] at hwS
      rcases hc.only (i', some !β) rfl hwS with h5 | h5
      · exact absurd (Prod.mk.inj h5).2 (by simp)
      · exact absurd (Prod.mk.inj h5).2 (by simp)

/-- A walk of forced choices is a walk of arrows. -/
theorem Carries.walk (h : Carries D π s) {l : ℕ} {x : ℕ → Z} {a b : ℕ → RowLabel m}
    (hw : IsWalk (π ⁻¹' S) (fun _ : Fin m => π ⁻¹' S) Prod.fst s l x a b) :
    D.Walk S l (fun k => π (x k)) (fun k => (a k).1) (fun k => (a k).2.getD ((b k).2.getD true)) fun k => (a k).2.isNone := by
  have key : ∀ k < l, _ := fun k hk => h.step (hw.1 k hk)
  constructor
  · intro k hk hf
    rcases key k hk with ⟨β, h1, h2, h3⟩ | ⟨β, h1, h2, h3⟩
    · rw [h1, h2]
      exact h3
    · rw [h2] at hf
      exact absurd hf (by simp)
  · intro k hk hf
    rcases key k hk with ⟨β, h1, h2, h3⟩ | ⟨β, h1, h2, h3⟩
    · rw [h1] at hf
      exact absurd hf (by simp)
    · have h4 : (a k).2.getD ((b k).2.getD true) = β := by rw [h2]; rfl
      rw [h4]
      exact h3
  · intro k hk hc hf
    rcases key k (by omega) with ⟨β, h1, h2, h3⟩ | ⟨β, h1, h2, h3⟩
    · rw [h1] at hf
      exact absurd hf (by simp)
    · by_contra h4
      refine hw.2 k hk (Prod.ext ?_ ?_)
      · rw [hc, h1]
      · rw [h1]
        rw [Bool.not_eq_false] at h4
        exact Option.isNone_iff_eq_none.1 h4
  · intro k hk hc hf hf'
    rcases key k (by omega) with ⟨β, h1, h2, h3⟩ | ⟨β, h1, h2, h3⟩
    · rcases key (k + 1) hk with ⟨β', h1', h2', h3'⟩ | ⟨β', h1', h2', h3'⟩
      · rw [h1'] at hf'
        exact absurd hf' (by simp)
      · have h4 : (a k).2.getD ((b k).2.getD true) = β := by rw [h1, h2]; rfl
        have h5 : (a (k + 1)).2.getD ((b (k + 1)).2.getD true) = β' := by rw [h2']; rfl
        rw [h4, h5]
        by_contra h6
        refine hw.2 k hk ?_
        rw [h2', h2, hc]
        have h7 : β' = β := by
          cases β <;> cases β' <;> first | rfl | exact absurd rfl h6
        rw [h7]
    · rw [h2] at hf
      exact absurd hf (by simp)

/-- A target with one source is a mark, and it is its own source. -/
theorem Carries.mark (h : Carries D π s) {q : Fin m × Z}
    (hq : IsMark (π ⁻¹' S) (fun _ : Fin m => π ⁻¹' S) Prod.fst s q) :
    D.Marked S q.1 (π q.2) ∧ ∀ x ∈ srcs (π ⁻¹' S) Prod.fst s q, x = q.2 := by
  have h1 : (s (q.1, none))⁻¹ • q.2 = q.2 := by rw [h.idl, inv_one, one_smul]
  have h2 : (s (q.1, none))⁻¹ • q.2 ∈ π ⁻¹' S := by
    rw [h1]
    exact hq.1
  refine ⟨⟨hq.1, fun b w hw hwS => ?_⟩, fun x hx => ?_⟩
  · rw [h.eq_back hw] at hwS
    have h3 := hq.label_unique (i := (q.1, some b)) (i' := (q.1, none)) rfl hwS rfl h2
    exact absurd (Prod.mk.inj h3).2 (by simp)
  · obtain ⟨i, hi, hxS, hix⟩ := mem_srcs.1 hx
    rw [← hix, hq.label_unique hi (hix ▸ hxS) (i' := (q.1, none)) rfl h2, h1]

variable {W N : ℕ} {G : Set (FreeGroup (Fin m × Bool))}

/-- The number of edges for all labels except the identities. -/
theorem Carries.card_edges_le (h : Carries D π s) (hedge : ∀ (Y : Finset 𝔼) (K : Finset (𝔼 × (Fin m × Bool))),
      (∀ e ∈ K, e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) → (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card)
    (Y : Finset Z) (K : Finset (Z × RowLabel m)) (hK : ∀ e ∈ K, e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y ∧ e.2 ≠ idLabel e.2.1) :
    (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card := by
  let f : Z × RowLabel m → 𝔼 × (Fin m × Bool) := fun e => (π e.1, (e.2.1, e.2.2.getD true))
  have h1 : ∀ e ∈ K, ∃ b, e.2 = (e.2.1, some b) := by
    rintro ⟨x, j, _ | b⟩ he
    · exact absurd rfl (hK _ he).2.2
    · exact ⟨b, rfl⟩
  have h2 : (K.image f).card = K.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨x, i⟩ he ⟨x', i'⟩ he' hff
    obtain ⟨b, hb⟩ := h1 _ he
    obtain ⟨b', hb'⟩ := h1 _ he'
    obtain ⟨h3, h4⟩ := Prod.mk.inj hff
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    dsimp only at hb hb' h3 h5 h6
    rw [hb, hb'] at h6
    refine Prod.ext (h.inj h3) ?_
    dsimp only
    rw [hb, hb', h5]
    exact congrArg (fun o => (i'.1, some o)) h6
  have h3 := hedge (Y.image π) (K.image f) (by
    intro e he
    obtain ⟨⟨x, i⟩, he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨b, hb⟩ := h1 _ he'
    obtain ⟨h4, h5, -⟩ := hK _ he'
    dsimp only at hb h4 h5
    refine ⟨Finset.mem_image_of_mem _ h4, ?_⟩
    have h6 : D.move (f (x, i)).2 (f (x, i)).1 = π (s i • x) := by
      rw [hb, h.move]
      rfl
    rw [h6]
    exact Finset.mem_image_of_mem _ h5)
  rwa [h2, Finset.card_image_of_injective _ h.inj] at h3

/-- The conditions that the proof of Lemma 9 uses. -/
theorem RowData.Good.shortChoices (hg : D.Good S W G) (h : Carries D π s) (hm : 2 ≤ m)
    (hG : ∀ g ∈ wordBall (Prod.fst : RowLabel m → Fin m) idLabel (4 * N), toLetters g ∈ G)
    (hedge : ∀ (Y : Finset 𝔼) (K : Finset (𝔼 × (Fin m × Bool))), (∀ e ∈ K, e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) →
      (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card) :
    ShortChoices (π ⁻¹' S) (fun _ : Fin m => π ⁻¹' S) Prod.fst s idLabel W N 2 where
  row_idl _ := rfl
  s_idl := h.idl
  rows := Fin.nontrivial_iff_two_le.2 hm
  sub _ := Set.Subset.rfl
  one_le q hq := one_le_deg (i := (q.1, none)) rfl (by
    rw [h.idl, inv_one, one_smul]
    exact hq)
  le_three q _ := (deg_le_card (F := (Finset.univ : Finset (Option Bool)).image fun o => (q.1, o)) fun i hi _ =>
    Finset.mem_image.2 ⟨i.2, Finset.mem_univ _, Prod.ext hi.symm rfl⟩).trans (Finset.card_image_le.trans le_rfl)
  walk x a b hw := hg.walk _ _ _ _ (h.walk hw)
  marks := by
    intro l x a b q q' hw hq hq' hx hx'
    obtain ⟨h1, h2⟩ := h.mark hq
    obtain ⟨h3, h4⟩ := h.mark hq'
    have h5 := h2 _ hx
    have h6 := h4 _ hx'
    obtain ⟨h7, h8⟩ := hg.ends l _ _ _ _ q.1 q'.1 (h.walk hw) (by rw [h5]; exact h1) (by rw [h6]; exact h3)
    refine Prod.ext h8 ?_
    rw [← h5, ← h6, h7]
  words := by
    intro q hq g hgW g' hgW' heq
    have h1 := hg.words q.1 (π q.2) (h.mark hq).1 _ (hG g hgW) _ (hG g' hgW') (by rw [← h.word, ← h.word, heq])
    rw [← ofLetters_toLetters _ g hgW, ← ofLetters_toLetters _ g' hgW', h1]
  few := by
    intro q hq Q hQ
    by_contra h1
    obtain ⟨v⟩ : Nonempty (Fin 3 ↪ Q) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega)
    choose g hgW hgq using fun a => (hQ (v a) (v a).2).2
    have h2 : ∀ a, FreeGroup.lift D.move (toLetters (g a)) (π q.2) = π (v a).1.2 := fun a => by rw [← h.word, hgq]
    refine hg.marks q.1 (π q.2) (h.mark hq).1 (fun a => toLetters (g a)) (fun a => (v a).1.1) (fun a => ⟨hG _ (hgW a), ?_⟩) ?_
    · rw [h2]
      exact (h.mark (hQ (v a) (v a).2).1).1
    · intro a a' haa
      obtain ⟨h3, h4⟩ := Prod.mk.inj haa
      refine v.injective (Subtype.ext (Prod.ext h4 (h.inj ?_)))
      rw [← h2, ← h2, h3]
  edges Y K hK := h.card_edges_le hedge Y K fun e he => ⟨(hK e he).1, (hK e he).2.1, (hK e he).2.2.1⟩
  reserved := Or.inl le_rfl

/-- **The conditions of Lemma 9** in dimension three. -/
theorem RowData.Good.criterion (hg : D.Good S W G) (h : Carries D π s) (hm : 2 ≤ m) (hW : 1 ≤ W)
    (hN : 24 * (Fintype.card (RowLabel m) ^ 2 + 1) ^ W ≤ N)
    (hG : ∀ g ∈ wordBall (Prod.fst : RowLabel m → Fin m) idLabel (4 * N), toLetters g ∈ G)
    (hedge : ∀ (Y : Finset 𝔼) (K : Finset (𝔼 × (Fin m × Bool))), (∀ e ∈ K, e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) →
      (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card) :
    Criterion (π ⁻¹' S) (fun _ : Fin m => π ⁻¹' S) Prod.fst s idLabel W N :=
  (hg.shortChoices h hm hG hedge).criterion (by norm_num) hW hN (fun _ hq => (h.mark hq).2) fun Y K _ hK =>
    h.card_edges_le hedge Y K hK

end Paper4
