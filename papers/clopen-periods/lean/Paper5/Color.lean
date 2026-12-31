import Paper1.ClopenCover
import Mathlib.Data.Finset.Max

/-!
# Colorings and separated sets (Lemma 12)

A finite cover by clopen independent sets suffices. Recolor each set in
turn, avoiding every current neighbor color. The sets may overlap.
-/

namespace Paper5

open Set

variable {Γ : Type*} [Group Γ] (S : Finset Γ)

/-- The proper colorings of the right Cayley graph with the palette in §10.1. -/
def Coloring := {c : Γ → Fin (S.card + 1) // ∀ x : Γ, ∀ s ∈ S, c (x * s) ≠ c x}

namespace Coloring

instance : TopologicalSpace (Coloring S) :=
  inferInstanceAs (TopologicalSpace {c : Γ → Fin (S.card + 1) //
    ∀ x : Γ, ∀ s ∈ S, c (x * s) ≠ c x})

instance : T2Space (Coloring S) :=
  inferInstanceAs (T2Space {c : Γ → Fin (S.card + 1) //
    ∀ x : Γ, ∀ s ∈ S, c (x * s) ≠ c x})

instance : TotallyDisconnectedSpace (Coloring S) :=
  inferInstanceAs (TotallyDisconnectedSpace {c : Γ → Fin (S.card + 1) //
    ∀ x : Γ, ∀ s ∈ S, c (x * s) ≠ c x})

instance [Countable Γ] : TopologicalSpace.MetrizableSpace (Coloring S) :=
  TopologicalSpace.MetrizableSpace.subtype {c : Γ → Fin (S.card + 1) |
    ∀ x : Γ, ∀ s ∈ S, c (x * s) ≠ c x}

instance : MulAction Γ (Coloring S) where
  smul h c := ⟨fun t => c.1 (h⁻¹ * t), fun t s hs => by
    change c.1 (h⁻¹ * (t * s)) ≠ c.1 (h⁻¹ * t)
    rw [← mul_assoc]
    exact c.2 _ s hs⟩
  one_smul c := by
    apply Subtype.ext
    funext t
    change c.1 ((1 : Γ)⁻¹ * t) = c.1 t
    simp
  mul_smul g h c := by
    apply Subtype.ext
    funext t
    change c.1 ((g * h)⁻¹ * t) = c.1 (h⁻¹ * (g⁻¹ * t))
    simp only [mul_inv_rev, mul_assoc]

variable {S}

@[simp] theorem smul_apply (g : Γ) (c : Coloring S) (x : Γ) :
    (g • c).1 x = c.1 (g⁻¹ * x) := rfl

theorem continuous_eval (x : Γ) : Continuous (fun c : Coloring S => c.1 x) :=
  (continuous_apply x).comp continuous_subtypeVal

instance : ContinuousConstSMul Γ (Coloring S) where
  continuous_const_smul g :=
    (continuous_pi fun t => continuous_eval (S := S) (g⁻¹ * t)).subtype_mk _

/-- Compactness of the coloring layer follows from the closed edge constraints. -/
instance : CompactSpace (Coloring S) := by
  let T := {c : Γ → Fin (S.card + 1) | ∀ x : Γ, ∀ s ∈ S, c (x * s) ≠ c x}
  have hT : IsClosed T := by
    simp only [T, ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun s => isClosed_iInter fun _ => ?_
    have hc : Continuous (fun c : Γ → Fin (S.card + 1) => (c (x * s), c x)) :=
      (continuous_apply (x * s)).prodMk (continuous_apply x)
    exact (isClosed_discrete {p : Fin (S.card + 1) × Fin (S.card + 1) | p.1 ≠ p.2}).preimage hc
  exact isCompact_iff_compactSpace.mp hT.isCompact

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  [ZeroDimensionalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]

omit [Group Γ] in
theorem spare (v : S → Fin (S.card + 1)) :
    ∃ i, ∀ s, v s ≠ i := by
  by_contra! h
  have := Fintype.card_le_of_surjective v h
  simp at this

omit [Group Γ] in
/-- The least available color in Lemma 12(a) and the extension step of §10. -/
theorem least_spare (v : S → Fin (S.card + 1)) :
    ∃ i, (∀ s, v s ≠ i) ∧ ∀ j, (∀ s, v s ≠ j) → i ≤ j := by
  classical
  let T := Finset.univ.filter fun i => ∀ s, v s ≠ i
  obtain ⟨i,hi⟩ := spare v
  have h : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact ⟨T.min' h,(Finset.mem_filter.mp (T.min'_mem h)).2,
    fun j hj => T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

/-- A clopen coloring with one more color than there are elements of `S`. -/
theorem exists_palette (h1 : (1 : Γ) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hfree : ∀ (g : Γ) (z : Z), g • z = z → g = 1) :
    ∃ c : Z → Fin (S.card + 1), Continuous c ∧ ∀ z : Z, ∀ s ∈ S, c (s • z) ≠ c z := by
  classical
  have localCover (z : Z) : ∃ U : Set Z, IsClopen U ∧ z ∈ U ∧
      ∀ s ∈ S, ∀ x ∈ U, s • x ∉ U := by
    have hm : ∀ s ∈ (S : Set Γ), ∀ x ∈ ({z} : Set Z), s • x ∉ ({z} : Set Z) := by
      rintro s hs x (rfl : x = z) hx
      exact h1 ((hfree s x hx) ▸ (show s ∈ S from hs))
    obtain ⟨U, hu, hz, h⟩ := Paper1.exists_isClopen_moved S.finite_toSet isCompact_singleton hm
    exact ⟨U, hu, hz rfl, h⟩
  choose U hu hz hind using localCover
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U (fun z => (hu z).isOpen)
    (fun z _ => mem_iUnion.mpr ⟨z, hz z⟩)
  choose avoid hav using (fun v : S → Fin (S.card + 1) => least_spare v)
  have havc : Continuous avoid := continuous_of_discreteTopology
  have aux (D : Finset Z) : ∃ c : Z → Fin (S.card + 1), Continuous c ∧
      ∀ i ∈ D, ∀ z ∈ U i, ∀ s ∈ S, c (s • z) ≠ c z := by
    induction D using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, continuous_const, by simp⟩
    | @insert i D _ ih =>
      obtain ⟨c, hc, hp⟩ := ih
      let d := fun z : Z => avoid (fun s : S => c (s.val • z))
      have hd : Continuous d := havc.comp (continuous_pi fun s =>
        hc.comp (continuous_const_smul s.val))
      let f := (U i).piecewise d c
      have hf : Continuous f := hd.piecewise (by simp [(hu i).frontier_eq]) hc
      have newColor (z : Z) (h : z ∈ U i) (s : Γ) (hs : s ∈ S) : f (s • z) ≠ f z := by
        unfold f
        rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_notMem _ _ _ (hind i s hs z h)]
        exact (hav (fun t : S => c (t.val • z))).1 ⟨s, hs⟩
      refine ⟨f, hf, ?_⟩
      intro j hj z hz' s hs
      by_cases h : z ∈ U i
      · exact newColor z h s hs
      by_cases h' : s • z ∈ U i
      · simpa only [inv_smul_smul] using (newColor (s • z) h' s⁻¹ (hsym s hs)).symm
      · unfold f
        rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h']
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (h hz').elim
        · exact hp j hj z hz' s hs
  obtain ⟨c, hc, hp⟩ := aux F
  refine ⟨c, hc, fun z => ?_⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  exact hp i hi z hzi

/-- Lemma 12(a). No countability or infinitude is needed. -/
theorem exists_equivariant (h1 : (1 : Γ) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hfree : ∀ (g : Γ) (z : Z), g • z = z → g = 1) :
    ∃ k : Z → Coloring S, Continuous k ∧ ∀ (g : Γ) z, k (g • z) = g • k z := by
  obtain ⟨c, hc, hp⟩ := exists_palette h1 hsym hfree
  let k : Z → Coloring S := fun z => ⟨fun t => c (t⁻¹ • z), fun t s hs => by
    change c ((t * s)⁻¹ • z) ≠ c (t⁻¹ • z)
    rw [mul_inv_rev, mul_smul]
    exact hp _ _ (hsym s hs)⟩
  refine ⟨k, (continuous_pi fun t => hc.comp (continuous_const_smul t⁻¹)).subtype_mk _, ?_⟩
  intro g z
  apply Subtype.ext
  funext t
  change c (t⁻¹ • g • z) = c ((g⁻¹ * t)⁻¹ • z)
  rw [mul_inv_rev, inv_inv, mul_smul]

open scoped Pointwise

/-- Marks after colors strictly below `n`. The eligible set `A` permits the
same construction on the unoccupied sites in §13.2. -/
def round (c : Coloring S) (A : Set Γ) : ℕ → Set Γ
  | 0 => ∅
  | n + 1 => {x | x ∈ round c A n ∨ x ∈ A ∧ (c.1 x).val = n ∧
      ∀ s ∈ S, x * s ∉ round c A n}

theorem mem_round (c : Coloring S) (A : Set Γ) (n : ℕ) (x : Γ) :
    x ∈ c.round A (n + 1) ↔ x ∈ c.round A n ∨ x ∈ A ∧ (c.1 x).val = n ∧
      ∀ s ∈ S, x * s ∉ c.round A n := Iff.rfl

/-- The maximal independent subset of `A` selected in color order. -/
def greedy (c : Coloring S) (A : Set Γ) := c.round A (S.card + 1)

theorem greedy_subset (c : Coloring S) (A : Set Γ) : c.greedy A ⊆ A := by
  suffices ∀ n, c.round A n ⊆ A from this _
  intro n
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    intro x hx
    rcases (mem_round c A n x).mp hx with h | h
    · exact ih h
    · exact h.1

theorem greedy_separated (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (c : Coloring S) (A : Set Γ)
    {x y : Γ} (hx : x ∈ c.greedy A) (hy : y ∈ c.greedy A) : x⁻¹ * y ∉ S := by
  have sep (n : ℕ) (z : Γ) (s : Γ) (hs : s ∈ S) :
      z ∈ c.round A n → z * s ∉ c.round A n := by
    induction n with
    | zero => simp [round]
    | succ n ih =>
      rw [mem_round, mem_round]
      rintro (h | h) (h' | h')
      · exact ih h h'
      · exact h'.2.2 s⁻¹ (hsym s hs) (by simpa using h)
      · exact h.2.2 s hs h'
      · exact c.2 z s hs (Fin.ext (h'.2.1.trans h.2.1.symm))
  intro hs
  exact sep _ x _ hs hx (by simpa [greedy] using hy)

theorem greedy_covers (c : Coloring S) (A : Set Γ) {x : Γ} (hx : x ∈ A) :
    ∃ s ∈ insert (1 : Γ) (S : Set Γ), x * s ∈ c.greedy A := by
  have covers (n : ℕ) (hn : (c.1 x).val < n) :
      ∃ s ∈ insert (1 : Γ) (S : Set Γ), x * s ∈ c.round A n := by
    induction n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | h
      · obtain ⟨s, hs, hm⟩ := ih h
        exact ⟨s, hs, (mem_round _ _ _ _).mpr (.inl hm)⟩
      by_cases h' : ∀ s ∈ S, x * s ∉ c.round A n
      · exact ⟨1, mem_insert _ _, by
          rw [mul_one, mem_round]; exact .inr ⟨hx, h, h'⟩⟩
      · push Not at h'
        obtain ⟨s, hs, hm⟩ := h'
        exact ⟨s, mem_insert_of_mem 1 hs, (mem_round _ _ _ _).mpr (.inl hm)⟩
  exact covers _ (c.1 x).isLt

theorem greedy_smul (c : Coloring S) (A : Set Γ) (g : Γ) :
    (g • c).greedy (g • A) = g • c.greedy A := by
  have equiv (n : ℕ) (x : Γ) :
      x ∈ (g • c).round (g • A) n ↔ g⁻¹ * x ∈ c.round A n := by
    induction n generalizing x with
    | zero => simp [round]
    | succ n ih =>
      simp only [mem_round, ih, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, smul_apply, mul_assoc]
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  exact equiv _ _

/-- The finite test window is exactly the bound stated after Lemma 12(b). -/
def window (S : Finset Γ) (n : ℕ) := (insert (1 : Γ) (S : Set Γ)) ^ n

theorem window_finite (S : Finset Γ) (n : ℕ) : (window S n).Finite := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    unfold window
    rw [pow_succ]
    exact ih.mul (S.finite_toSet.insert 1)

theorem greedy_local (c d : Coloring S) (A B : Set Γ) (x : Γ)
    (h : ∀ t ∈ window S S.card, c.1 (x * t) = d.1 (x * t) ∧ (x * t ∈ A ↔ x * t ∈ B)) :
    x ∈ c.greedy A ↔ x ∈ d.greedy B := by
  have localRound (n : ℕ) (z : Γ)
      (he : ∀ t ∈ window S n, c.1 (z * t) = d.1 (z * t) ∧ (z * t ∈ A ↔ z * t ∈ B)) :
      z ∈ c.round A (n + 1) ↔ z ∈ d.round B (n + 1) := by
    have h0 : c.1 z = d.1 z ∧ (z ∈ A ↔ z ∈ B) := by
      simpa only [mul_one] using he 1 (one_mem_pow (mem_insert _ _))
    induction n generalizing z with
    | zero => simp [round, h0.1, h0.2]
    | succ n ih =>
      have sub (s : Γ) (hs : s ∈ insert (1 : Γ) (S : Set Γ)) :
          z * s ∈ c.round A (n + 1) ↔ z * s ∈ d.round B (n + 1) := by
        have hh (t : Γ) (ht : t ∈ window S n) :
            c.1 (z * s * t) = d.1 (z * s * t) ∧ (z * s * t ∈ A ↔ z * s * t ∈ B) := by
          rw [mul_assoc]
          apply he
          unfold window
          rw [pow_succ']
          exact Set.mul_mem_mul hs ht
        exact ih _ hh (by simpa only [mul_one] using hh 1 (one_mem_pow (mem_insert _ _)))
      have same := sub 1 (mem_insert _ _)
      rw [mul_one] at same
      rw [mem_round c, mem_round d, same, h0.1, h0.2]
      exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun s => forall_congr' fun hs =>
          not_congr (sub s (mem_insert_of_mem _ hs)))))
  exact localRound S.card x h

/-- Clopen membership tests, also when the eligible sites vary with the input. -/
theorem greedy_clopen {Y : Type*} [TopologicalSpace Y] {f : Y → Coloring S}
    (hf : Continuous f) {A : Y → Set Γ} (hA : ∀ x, IsClopen {y | x ∈ A y}) (x : Γ) :
    IsClopen {y | x ∈ (f y).greedy (A y)} := by
  have aux (n : ℕ) (z : Γ) : IsClopen {y | z ∈ (f y).round (A y) n} := by
    induction n generalizing z with
    | zero => simpa [round] using (isClopen_empty : IsClopen (∅ : Set Y))
    | succ n ih =>
      have ht : IsClopen {y | ((f y).1 z).val = n} :=
        (isClopen_discrete {i : Fin (S.card + 1) | i.val = n}).preimage
          ((continuous_eval z).comp hf)
      have hall : IsClopen {y | ∀ s ∈ S, z * s ∉ (f y).round (A y) n} := by
        simp only [Set.ofPred_forall]
        exact isClopen_biInter_finset fun s _ => (ih (z * s)).compl
      exact (ih z).union ((hA z).inter (ht.inter hall))
  exact aux _ x

/-- Lemma 12(b), with both the common finite window and clopen tests. -/
theorem separated_sets (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ N : Coloring S → Set Γ, ∃ F : Set Γ, F.Finite ∧
      (∀ c, ∀ x ∈ N c, ∀ y ∈ N c, x⁻¹ * y ∉ S) ∧
      (∀ c x, ∃ s ∈ insert (1 : Γ) (S : Set Γ), x * s ∈ N c) ∧
      (∀ (g : Γ) c, N (g • c) = g • N c) ∧
      (∀ (c d : Coloring S) (x : Γ), (∀ t ∈ F, c.1 (x * t) = d.1 (x * t)) →
        (x ∈ N c ↔ x ∈ N d)) ∧
      (∀ x, IsClopen {c | x ∈ N c}) := by
  refine ⟨fun c => c.greedy univ, window S S.card, window_finite S S.card,
    fun c _ hx _ hy => greedy_separated hsym c _ hx hy,
    fun c x => greedy_covers c _ (mem_univ x), ?_, ?_, ?_⟩
  · intro g c
    simpa using greedy_smul c univ g
  · intro c d x he
    exact greedy_local c d univ univ x fun t ht => ⟨he t ht, Iff.rfl⟩
  · intro x
    exact greedy_clopen (S := S) (A := fun _ => univ) continuous_id (fun _ => isClopen_univ) x

end Coloring
end Paper5
