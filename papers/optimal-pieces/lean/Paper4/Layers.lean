import Paper4.WordForest

/-!
# Paper 4: forced walks and layers of targets (Section 7.3)

A target with two available labels joins two sources. This gives the graph `J` of the paper. A walk in it never goes straight back.
We reach the targets of an indecomposable set in layers, where neighbors have a common source. The first way to a new target passes
through targets of the earlier layers. If these allow two labels each, we obtain a walk in `J`.
-/

namespace Paper4

open scoped Classical

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z]

/-- A step from the source of the label `a` to the source of the label `b` at a target that allows only these two labels. -/
structure ChoiceStep (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (a b : ι) (x x' : Z) : Prop where
  ne : a ≠ b
  row_eq : row b = row a
  mem : x ∈ S
  mem' : x' ∈ S
  eq : s b • x' = s a • x
  target : s a • x ∈ T (row a)
  only : ∀ i, row i = row a → (s i)⁻¹ • s a • x ∈ S → i = a ∨ i = b

/-- A walk of length `l` in the graph of forced choices that never goes straight back. -/
def IsWalk (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (l : ℕ) (x : ℕ → Z) (a b : ℕ → ι) : Prop :=
  (∀ k < l, ChoiceStep S T row s (a k) (b k) (x k) (x (k + 1))) ∧ ∀ k, k + 1 < l → a (k + 1) ≠ b k

variable [Fintype ι]

/-- The number of available labels at a target. -/
noncomputable def deg (S : Set Z) (row : ι → J) (s : ι → Γ) (q : J × Z) : ℕ :=
  (Finset.univ.filter fun i => row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S).card

/-- A target with one available label. The paper puts a mark at its source. -/
def IsMark (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (q : J × Z) : Prop := q.2 ∈ T q.1 ∧ deg S row s q = 1

/-- Two targets have a common source. -/
def Share (S : Set Z) (row : ι → J) (s : ι → Γ) (q q' : J × Z) : Prop := ∃ x, x ∈ srcs S row s q ∧ x ∈ srcs S row s q'

/-- The targets of `E` that are reached from `D` in at most `k` steps between targets with a common source. -/
noncomputable def layer (S : Set Z) (row : ι → J) (s : ι → Γ) (E D : Finset (J × Z)) : ℕ → Finset (J × Z)
  | 0 => D
  | k + 1 => layer S row s E D k ∪ E.filter fun q => ∃ q' ∈ layer S row s E D k, Share S row s q q'

variable {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ} {E D : Finset (J × Z)}

theorem layer_subset (hD : D ⊆ E) (k : ℕ) : layer S row s E D k ⊆ E := by
  induction k with
  | zero => exact hD
  | succ k ih => exact Finset.union_subset ih (Finset.filter_subset _ _)

theorem layer_succ (k : ℕ) : layer S row s E D k ⊆ layer S row s E D (k + 1) := Finset.subset_union_left

theorem layer_mono {k l : ℕ} (h : k ≤ l) : layer S row s E D k ⊆ layer S row s E D l := by
  induction l, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ l _ ih => exact ih.trans (layer_succ l)

theorem mem_layer_succ {k : ℕ} {q q' : J × Z} (hq : q ∈ E) (hq' : q' ∈ layer S row s E D k) (h : Share S row s q q') :
    q ∈ layer S row s E D (k + 1) := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, q', hq', h⟩)

/-- The layers of an indecomposable set grow until they fill it. -/
theorem layer_eq (hE : Indecomposable S row s E) (hD : D ⊆ E) (hne : D.Nonempty) {k : ℕ}
    (h : layer S row s E D (k + 1) = layer S row s E D k) : layer S row s E D k = E := by
  by_contra hcon
  have h1 := layer_subset (S := S) (row := row) (s := s) hD k
  have h2 : (E \ layer S row s E D k).Nonempty := Finset.sdiff_nonempty.2 fun h2 => hcon (h1.antisymm h2)
  refine hE (layer S row s E D k) (E \ layer S row s E D k) (Finset.union_sdiff_of_subset h1)
    (hne.mono (layer_mono (Nat.zero_le k))) h2 Finset.disjoint_sdiff ?_
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨q, hq, hxq⟩ := mem_nbhd.1 hx
  obtain ⟨q', hq', hxq'⟩ := mem_nbhd.1 hx'
  obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hq'
  refine h4 ?_
  rw [← h]
  exact mem_layer_succ h3 hq ⟨x, hxq', hxq⟩

theorem le_card_layer (hE : Indecomposable S row s E) (hD : D ⊆ E) (hne : D.Nonempty) (k : ℕ) :
    k + 1 ≤ (layer S row s E D k).card ∨ layer S row s E D k = E := by
  induction k with
  | zero => exact Or.inl hne.card_pos
  | succ k ih =>
    by_cases h : layer S row s E D (k + 1) = layer S row s E D k
    · exact Or.inr (h.trans (layer_eq hE hD hne h))
    · rcases ih with ih | ih
      · left
        have h1 : layer S row s E D k ⊂ layer S row s E D (k + 1) :=
          Finset.ssubset_iff_subset_ne.2 ⟨layer_succ k, fun e => h e.symm⟩
        have := Finset.card_lt_card h1
        omega
      · exact absurd (((layer_subset hD (k + 1)).trans_eq ih.symm).antisymm (layer_succ k)) h

theorem layer_card_eq (hE : Indecomposable S row s E) (hD : D ⊆ E) (hne : D.Nonempty) {k : ℕ} (hk : E.card ≤ k + 1) :
    layer S row s E D k = E := by
  rcases le_card_layer hE hD hne k with h | h
  · exact Finset.eq_of_subset_of_card_le (layer_subset hD k) (hk.trans h)
  · exact h

/-- Going on from a target that has been reached. -/
theorem layer_trans {q p : J × Z} {k : ℕ} (hp : p ∈ layer S row s E {q} k) (l : ℕ) :
    ∀ q' ∈ layer S row s E {p} l, q' ∈ layer S row s E {q} (k + l) := by
  induction l with
  | zero =>
    intro q' hq'
    rw [Finset.mem_singleton.1 hq']
    exact hp
  | succ l ih =>
    intro q' hq'
    rcases Finset.mem_union.1 hq' with h | h
    · exact layer_succ _ (ih q' h)
    · obtain ⟨hE, q'', h1, h2⟩ := Finset.mem_filter.1 h
      exact mem_layer_succ hE (ih q'' h1) h2

/-- Going back. -/
theorem layer_symm {q : J × Z} (hq : q ∈ E) (k : ℕ) : ∀ p ∈ layer S row s E {q} k, q ∈ layer S row s E {p} k := by
  induction k with
  | zero =>
    intro p hp
    rw [Finset.mem_singleton.1 hp]
    exact Finset.mem_singleton_self q
  | succ k ih =>
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact layer_succ _ (ih p h)
    · obtain ⟨-, p', h1, x, h2, h3⟩ := Finset.mem_filter.1 h
      have h4 : p' ∈ layer S row s E {p} 1 := mem_layer_succ (layer_subset (Finset.singleton_subset_iff.2 hq) k h1)
        (Finset.mem_singleton_self p : p ∈ layer S row s E {p} 0) ⟨x, h3, h2⟩
      have h5 := layer_trans h4 k q (ih p' h1)
      rwa [Nat.add_comm] at h5

theorem card_layer_succ_le (k : ℕ) :
    (layer S row s E D (k + 1)).card ≤ (Fintype.card ι ^ 2 + 1) * (layer S row s E D k).card := by
  have h1 : (E.filter fun q => ∃ q' ∈ layer S row s E D k, Share S row s q q') ⊆
      (layer S row s E D k ×ˢ (Finset.univ : Finset (ι × ι))).image
        fun p : (J × Z) × ι × ι => (row p.2.2, s p.2.2 • (s p.2.1)⁻¹ • p.1.2) := by
    intro q hq
    obtain ⟨-, q', hq', x, hx, hx'⟩ := Finset.mem_filter.1 hq
    obtain ⟨i, hi, -, hix⟩ := mem_srcs.1 hx
    obtain ⟨i', hi', -, hix'⟩ := mem_srcs.1 hx'
    refine Finset.mem_image.2 ⟨(q', i', i), Finset.mem_product.2 ⟨hq', Finset.mem_univ _⟩, Prod.ext hi ?_⟩
    change s i • (s i')⁻¹ • q'.2 = q.2
    rw [hix', ← hix, smul_inv_smul]
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod] at h2
  have h3 := Finset.card_union_le (layer S row s E D k) (E.filter fun q => ∃ q' ∈ layer S row s E D k, Share S row s q q')
  change (layer S row s E D k ∪ _).card ≤ _
  refine h3.trans ?_
  calc _ ≤ (layer S row s E D k).card + (layer S row s E D k).card * (Fintype.card ι * Fintype.card ι) :=
        Nat.add_le_add_left h2 _
    _ = _ := by ring

theorem card_layer_le (k : ℕ) : (layer S row s E D k).card ≤ (Fintype.card ι ^ 2 + 1) ^ k * D.card := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    refine (card_layer_succ_le k).trans ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
    ring

section Walks

theorem deg_two_only {q : J × Z} (h : deg S row s q = 2) {i i' : ι} (hii : i ≠ i') (hi : row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S)
    (hi' : row i' = q.1 ∧ (s i')⁻¹ • q.2 ∈ S) {k : ι} (hk : row k = q.1 ∧ (s k)⁻¹ • q.2 ∈ S) : k = i ∨ k = i' := by
  have h1 : ({i, i'} : Finset ι) = Finset.univ.filter fun i => row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      · rw [Finset.mem_singleton.1 ha]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩
    · rw [Finset.card_pair hii]
      exact h.le
  have h2 : k ∈ ({i, i'} : Finset ι) := by
    rw [h1]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
  simpa using h2

theorem choiceStep_of_deg {q : J × Z} (hq : q.2 ∈ T q.1) (h : deg S row s q = 2) {i i' : ι} (hii : i ≠ i')
    (hi : row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S) (hi' : row i' = q.1 ∧ (s i')⁻¹ • q.2 ∈ S) :
    ChoiceStep S T row s i i' ((s i)⁻¹ • q.2) ((s i')⁻¹ • q.2) where
  ne := hii
  row_eq := hi'.1.trans hi.1.symm
  mem := hi.2
  mem' := hi'.2
  eq := by rw [smul_inv_smul, smul_inv_smul]
  target := by
    rw [smul_inv_smul, hi.1]
    exact hq
  only := fun k hk hkS => deg_two_only h hii hi hi' ⟨hk.trans hi.1, by rwa [smul_inv_smul] at hkS⟩

/-- One more step at the end of a walk. -/
theorem IsWalk.snoc {l : ℕ} {x : ℕ → Z} {a b : ℕ → ι} (h : IsWalk S T row s l x a b) {i i' : ι} {x' : Z}
    (hs : ChoiceStep S T row s i i' (x l) x') (hi : 0 < l → i ≠ b (l - 1)) :
    ∃ (x₂ : ℕ → Z) (a₂ b₂ : ℕ → ι), IsWalk S T row s (l + 1) x₂ a₂ b₂ ∧ x₂ 0 = x 0 ∧ x₂ (l + 1) = x' ∧ b₂ l = i' := by
  refine ⟨fun k => if k ≤ l then x k else x', fun k => if k < l then a k else i, fun k => if k < l then b k else i',
    ⟨fun k hk => ?_, fun k hk => ?_⟩, if_pos (Nat.zero_le l), if_neg (Nat.not_succ_le_self l), if_neg (lt_irrefl l)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · simp only [if_pos hk, if_pos hk.le, if_pos (Nat.succ_le_of_lt hk)]
      exact h.1 k hk
    · simp only [lt_irrefl, if_false, le_refl, if_true, if_neg (Nat.not_succ_le_self k)]
      exact hs
  · have hk' : k < l := by omega
    rcases Nat.lt_or_ge (k + 1) l with h1 | h1
    · simp only [if_pos hk', if_pos h1]
      exact h.2 k h1
    · obtain rfl : l = k + 1 := by omega
      simp only [lt_irrefl, if_false, if_pos hk']
      exact hi (Nat.succ_pos k)

/-- **The way to a new target.** If the targets of the first `l` layers outside of `D` allow two labels each, then a target that
appears in the next layer is reached by a walk of length `l`. -/
theorem exists_walk (hT : ∀ q ∈ E, q.2 ∈ T q.1) (hD : D ⊆ E) (l : ℕ) :
    (∀ q ∈ layer S row s E D l, q ∉ D → deg S row s q = 2) → ∀ q ∈ layer S row s E D (l + 1), q ∉ layer S row s E D l →
    ∃ (x : ℕ → Z) (a b : ℕ → ι), IsWalk S T row s l x a b ∧ x l ∈ srcs S row s q ∧
      (∃ q₁ ∈ layer S row s E D l, x l ∈ srcs S row s q₁) ∧ (∃ q₀ ∈ D, x 0 ∈ srcs S row s q₀) ∧
      (0 < l → (row (b (l - 1)), s (b (l - 1)) • x l) ∈ layer S row s E D l) := by
  induction l with
  | zero =>
    intro _ q hq hq'
    obtain h | h := Finset.mem_union.1 hq
    · exact absurd h hq'
    obtain ⟨-, q₁, hq₁, x, hx, hx₁⟩ := Finset.mem_filter.1 h
    obtain ⟨i, -⟩ := mem_srcs.1 hx
    exact ⟨fun _ => x, fun _ => i, fun _ => i, ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (by omega)⟩,
      hx, ⟨q₁, hq₁, hx₁⟩, ⟨q₁, hq₁, hx₁⟩, fun h => absurd h (lt_irrefl _)⟩
  | succ l ih =>
    intro hdeg q hq hq'
    obtain h | h := Finset.mem_union.1 hq
    · exact absurd h hq'
    obtain ⟨hqE, q₁, hq₁, x', hx', hx₁'⟩ := Finset.mem_filter.1 h
    have hq₁' : q₁ ∉ layer S row s E D l := fun h1 => hq' (mem_layer_succ hqE h1 ⟨x', hx', hx₁'⟩)
    obtain ⟨x, a, b, ⟨hw1, hw2⟩, hxq, ⟨q₂, hq₂, hxq₂⟩, hx0, hlast⟩ := ih (fun q hq => hdeg q (layer_succ l hq)) q₁ hq₁ hq₁'
    have hne : x l ≠ x' := by
      intro e
      rw [← e] at hx'
      exact hq' (mem_layer_succ hqE hq₂ ⟨x l, hx', hxq₂⟩)
    obtain ⟨i, hi, hiS, hix⟩ := mem_srcs.1 hxq
    obtain ⟨i', hi', hiS', hix'⟩ := mem_srcs.1 hx₁'
    have hii : i ≠ i' := by
      rintro rfl
      exact hne (hix.symm.trans hix')
    have hdeg₁ := hdeg q₁ hq₁ fun h1 => hq₁' (layer_mono (Nat.zero_le l) h1)
    have hstep := choiceStep_of_deg (hT q₁ (layer_subset hD _ hq₁)) hdeg₁ hii ⟨hi, hix ▸ hiS⟩ ⟨hi', hix' ▸ hiS'⟩
    rw [hix, hix'] at hstep
    have hback : 0 < l → i ≠ b (l - 1) := by
      intro h0 e
      have h2 := hlast h0
      rw [← e, show (row i, s i • x l) = q₁ from Prod.ext hi (by rw [← hix, smul_inv_smul])] at h2
      exact hq₁' h2
    obtain ⟨x₂, a₂, b₂, hw₂, h20, h2l, hb₂⟩ := IsWalk.snoc ⟨hw1, hw2⟩ hstep hback
    refine ⟨x₂, a₂, b₂, hw₂, h2l ▸ hx', ⟨q₁, hq₁, h2l ▸ hx₁'⟩, h20 ▸ hx0, fun _ => ?_⟩
    rw [Nat.add_sub_cancel, hb₂, h2l, show (row i', s i' • x') = q₁ from Prod.ext hi' (by rw [← hix', smul_inv_smul])]
    exact hq₁

/-- If the walks are shorter than `W`, then every target is within `W` layers of `D`. -/
theorem layer_eq_of_no_walk {W : ℕ} (hW : ∀ x a b, ¬IsWalk S T row s W x a b) (hT : ∀ q ∈ E, q.2 ∈ T q.1)
    (hE : Indecomposable S row s E) (hD : D ⊆ E) (hne : D.Nonempty) (hdeg : ∀ q ∈ E, q ∉ D → deg S row s q = 2) :
    layer S row s E D W = E := by
  by_contra hcon
  have h1 : layer S row s E D (W + 1) ≠ layer S row s E D W := fun h => hcon (layer_eq hE hD hne h)
  obtain ⟨q, hq, hq'⟩ : ∃ q ∈ layer S row s E D (W + 1), q ∉ layer S row s E D W := by
    by_contra h2
    push Not at h2
    exact h1 (Finset.Subset.antisymm h2 (layer_succ W))
  obtain ⟨x, a, b, hw, -⟩ := exists_walk hT hD W (fun q hq => hdeg q (layer_subset hD W hq)) q hq hq'
  exact hW x a b hw

/-- **One mark.** Let all targets of `E` allow one or two labels, and let no walk join two marks. Then the layers around a mark contain
no other mark. -/
theorem eq_of_marks (hT : ∀ q ∈ E, q.2 ∈ T q.1)
    (hJ : ∀ l x a b q q', IsWalk S T row s l x a b → IsMark S T row s q → IsMark S T row s q' → x 0 ∈ srcs S row s q →
      x l ∈ srcs S row s q' → q = q')
    (hdeg : ∀ q ∈ E, deg S row s q = 1 ∨ deg S row s q = 2) {q q' : J × Z} (hq : q ∈ E) {k₀ : ℕ}
    (hq' : q' ∈ layer S row s E {q} k₀) (h1 : deg S row s q = 1) (h1' : deg S row s q' = 1) : q = q' := by
  by_contra hne
  have hD : ({q} : Finset (J × Z)) ⊆ E := Finset.singleton_subset_iff.2 hq
  have hex : ∃ k, ∃ q'' ∈ layer S row s E {q} k, q'' ≠ q ∧ deg S row s q'' = 1 := ⟨k₀, q', hq', fun e => hne e.symm, h1'⟩
  obtain ⟨q'', hq'', hne', h2⟩ := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  generalize hk : Nat.find hex = k at hq'' hmin
  cases k with
  | zero => exact hne' (Finset.mem_singleton.1 hq'')
  | succ l =>
    have h3 : ∀ p ∈ layer S row s E {q} l, p ≠ q → deg S row s p ≠ 1 := fun p hp hpq hp1 =>
      hmin l (Nat.lt_succ_self l) ⟨p, hp, hpq, hp1⟩
    obtain ⟨x, a, b, hw, hxl, -, ⟨q₀, hq₀, hx0⟩, -⟩ := exists_walk hT hD l
      (fun p hp hpq => (hdeg p (layer_subset hD l hp)).resolve_left (h3 p hp fun e => hpq (Finset.mem_singleton.2 e))) q'' hq''
      fun h => h3 q'' h hne' h2
    rw [Finset.mem_singleton.1 hq₀] at hx0
    exact hne' (hJ l x a b q q'' hw ⟨hT q hq, h1⟩ ⟨hT q'' (layer_subset hD _ hq''), h2⟩ hx0 hxl).symm

/-- **The way from a mark to a source.** Let all targets of `E` allow one or two labels, and let no walk join two marks. If the
layers around a mark reach a target with the source `x`, then a walk leads from the source of the mark to `x`. -/
theorem exists_walk_to_source (hT : ∀ q ∈ E, q.2 ∈ T q.1)
    (hJ : ∀ l x a b q q', IsWalk S T row s l x a b → IsMark S T row s q → IsMark S T row s q' → x 0 ∈ srcs S row s q →
      x l ∈ srcs S row s q' → q = q')
    (hdeg : ∀ q ∈ E, deg S row s q = 1 ∨ deg S row s q = 2) {q' : J × Z} (hq' : q' ∈ E) (h1 : deg S row s q' = 1) {k : ℕ}
    {q : J × Z} (hq : q ∈ layer S row s E {q'} k) {x : Z} (hx : x ∈ srcs S row s q) :
    ∃ (l : ℕ) (y : ℕ → Z) (a b : ℕ → ι), IsWalk S T row s l y a b ∧ y 0 ∈ srcs S row s q' ∧ y l = x := by
  have hD : ({q'} : Finset (J × Z)) ⊆ E := Finset.singleton_subset_iff.2 hq'
  have hex : ∃ k, ∃ q ∈ layer S row s E {q'} k, (q ≠ q' ∧ deg S row s q = 1) ∨ x ∈ srcs S row s q := ⟨k, q, hq, Or.inr hx⟩
  obtain ⟨q₁, hq₁, h2⟩ := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  generalize hk : Nat.find hex = k₀ at hq₁ hmin
  cases k₀ with
  | zero =>
    have e : q₁ = q' := Finset.mem_singleton.1 hq₁
    have h3 : x ∈ srcs S row s q' := e ▸ h2.resolve_left fun h => h.1 e
    obtain ⟨i, -⟩ := mem_srcs.1 h3
    exact ⟨0, fun _ => x, fun _ => i, fun _ => i, ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (by omega)⟩,
      h3, rfl⟩
  | succ l =>
    have h3 : ∀ p ∈ layer S row s E {q'} l, ¬(p ≠ q' ∧ deg S row s p = 1) ∧ x ∉ srcs S row s p := fun p hp =>
      ⟨fun h => hmin l (Nat.lt_succ_self l) ⟨p, hp, Or.inl h⟩, fun h => hmin l (Nat.lt_succ_self l) ⟨p, hp, Or.inr h⟩⟩
    have hq₁l : q₁ ∉ layer S row s E {q'} l := fun h => h2.elim (h3 q₁ h).1 (h3 q₁ h).2
    have hne : q₁ ≠ q' := fun e => by
      have h4 : q' ∈ layer S row s E {q'} l :=
        layer_mono (Nat.zero_le l) (show q' ∈ layer S row s E {q'} 0 from Finset.mem_singleton_self q')
      exact hq₁l (by rwa [e])
    obtain ⟨y, a, b, hw, hyl, ⟨q₂, hq₂, hyq₂⟩, ⟨q₀, hq₀, hy0⟩, hlast⟩ := exists_walk hT hD l
      (fun p hp hpq => (hdeg p (layer_subset hD l hp)).resolve_left fun h =>
        (h3 p hp).1 ⟨fun e => hpq (Finset.mem_singleton.2 e), h⟩) q₁ hq₁ hq₁l
    rw [Finset.mem_singleton.1 hq₀] at hy0
    have hq₁E := layer_subset hD _ hq₁
    have hdeg₁ : deg S row s q₁ = 2 := (hdeg q₁ hq₁E).resolve_left fun h =>
      hne (hJ l y a b q' q₁ hw ⟨hT q' hq', h1⟩ ⟨hT q₁ hq₁E, h⟩ hy0 hyl).symm
    have hx₁ : x ∈ srcs S row s q₁ := h2.resolve_left fun h => by omega
    obtain ⟨i, hi, hiS, hix⟩ := mem_srcs.1 hyl
    obtain ⟨i', hi', hiS', hix'⟩ := mem_srcs.1 hx₁
    have hii : i ≠ i' := by
      rintro rfl
      exact (h3 q₂ hq₂).2 (hix'.symm.trans hix ▸ hyq₂)
    have hstep := choiceStep_of_deg (hT q₁ hq₁E) hdeg₁ hii ⟨hi, hix ▸ hiS⟩ ⟨hi', hix' ▸ hiS'⟩
    rw [hix, hix'] at hstep
    obtain ⟨y₂, a₂, b₂, hw₂, h20, h2l, -⟩ := hw.snoc hstep fun h0 e => by
      have h4 := hlast h0
      rw [← e, show (row i, s i • y l) = q₁ from Prod.ext hi (by rw [← hix, smul_inv_smul])] at h4
      exact hq₁l h4
    exact ⟨l + 1, y₂, a₂, b₂, hw₂, h20 ▸ hy0, h2l⟩

/-- **Long walks.** If every target of a finite set allows two labels and there are at most as many sources as targets, then there
are walks of every length. -/
theorem exists_long_walk (W : ℕ) (E : Finset (J × Z)) : E.Nonempty → (∀ q ∈ E, q.2 ∈ T q.1 ∧ deg S row s q = 2) →
    (nbhd S row s E).card ≤ E.card → ∃ (x : ℕ → Z) (a b : ℕ → ι), IsWalk S T row s W x a b := by
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hne hE hcard
    by_cases hrich : ∀ x ∈ nbhd S row s E, ∀ i, ∃ i', i' ≠ i ∧ (row i', s i' • x) ∈ E
    · -- every source has a second way on
      have step : ∀ p : {p : Z × ι // p.1 ∈ nbhd S row s E}, ∃ (a : ι) (p' : {p : Z × ι // p.1 ∈ nbhd S row s E}),
          a ≠ p.1.2 ∧ ChoiceStep S T row s a p'.1.2 p.1.1 p'.1.1 := by
        rintro ⟨⟨x, i⟩, hx⟩
        obtain ⟨a, ha, haE⟩ := hrich x hx i
        obtain ⟨hT, hdeg⟩ := hE _ haE
        obtain ⟨q, -, hxq⟩ := mem_nbhd.1 hx
        have hxS : x ∈ S := (mem_srcs.1 hxq).choose_spec.2.1
        obtain ⟨b, hb, hab⟩ : ∃ b, (row b = row a ∧ (s b)⁻¹ • s a • x ∈ S) ∧ b ≠ a := by
          have h1 : 1 < (Finset.univ.filter fun i => row i = row a ∧ (s i)⁻¹ • s a • x ∈ S).card := by
            change 1 < deg S row s (row a, s a • x)
            omega
          obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne h1 a
          exact ⟨b, (Finset.mem_filter.1 hb).2, hba⟩
        have h2 := choiceStep_of_deg (q := (row a, s a • x)) hT hdeg hab.symm ⟨rfl, by rw [inv_smul_smul]; exact hxS⟩ hb
        rw [inv_smul_smul] at h2
        exact ⟨a, ⟨((s b)⁻¹ • s a • x, b), mem_nbhd.2 ⟨_, haE, mem_srcs.2 ⟨b, hb.1, hb.2, rfl⟩⟩⟩, ha, h2⟩
      choose A F hA hF using step
      obtain ⟨q, hq⟩ := hne
      obtain ⟨i₀, hi₀⟩ : ∃ i, i ∈ Finset.univ.filter fun i => row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S := by
        refine Finset.card_pos.1 ?_
        change 0 < deg S row s q
        rw [(hE q hq).2]
        norm_num
      obtain ⟨-, hi₀, hx₀⟩ := Finset.mem_filter.1 hi₀
      let st : ℕ → {p : Z × ι // p.1 ∈ nbhd S row s E} := fun k =>
        F^[k] ⟨((s i₀)⁻¹ • q.2, i₀), mem_nbhd.2 ⟨q, hq, mem_srcs.2 ⟨i₀, hi₀, hx₀, rfl⟩⟩⟩
      have hst : ∀ k, st (k + 1) = F (st k) := fun k => Function.iterate_succ_apply' _ _ _
      refine ⟨fun k => (st k).1.1, fun k => A (st k), fun k => (st (k + 1)).1.2, fun k _ => ?_, fun k _ => hA (st (k + 1))⟩
      have h1 := hF (st k)
      rw [← hst] at h1
      exact h1
    · push Not at hrich
      obtain ⟨x, hx, i, hi⟩ := hrich
      obtain ⟨q, hq, hxq⟩ := mem_nbhd.1 hx
      obtain ⟨i₁, hi₁, hxS, hix⟩ := mem_srcs.1 hxq
      have only : ∀ q' ∈ E, ∀ i', row i' = q'.1 → (s i')⁻¹ • q'.2 = x → i' = i ∧ q' = (row i, s i • x) := by
        intro q' hq' i' h1 h2
        have h3 : (row i', s i' • x) = q' := Prod.ext h1 (by rw [← h2, smul_inv_smul])
        have h4 : i' = i := by
          by_contra h4
          exact hi i' h4 (h3 ▸ hq')
        exact ⟨h4, by rw [← h4, h3]⟩
      have hqi := (only q hq i₁ hi₁ hix).2
      have hx' : x ∉ nbhd S row s (E.erase q) := by
        intro h
        obtain ⟨q', hq', hxq'⟩ := mem_nbhd.1 h
        obtain ⟨i', h1, -, h2⟩ := mem_srcs.1 hxq'
        exact (Finset.mem_erase.1 hq').1 (((only q' (Finset.mem_of_mem_erase hq') i' h1 h2).2).trans hqi.symm)
      have hcard' : (nbhd S row s (E.erase q)).card ≤ (E.erase q).card := by
        have h1 : nbhd S row s (E.erase q) ⊆ (nbhd S row s E).erase x := fun y hy =>
          Finset.mem_erase.2 ⟨fun e => hx' (e ▸ hy), nbhd_mono (Finset.erase_subset _ _) hy⟩
        have h2 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem hx] at h2
        rw [Finset.card_erase_of_mem hq]
        omega
      rcases (E.erase q).eq_empty_or_nonempty with h0 | hne'
      · -- a single target has two labels, but only one source
        exfalso
        have hq1 : E = {q} := (Finset.erase_eq_empty_iff _ _).1 h0 |>.resolve_left hne.ne_empty
        have hone : ∀ y ∈ nbhd S row s E, y = x := fun y hy =>
          Finset.card_le_one.1 (hcard.trans_eq (by rw [hq1, Finset.card_singleton])) y hy x hx
        have h1 : 1 < (Finset.univ.filter fun i => row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S).card := by
          change 1 < deg S row s q
          rw [(hE q hq).2]
          norm_num
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
        have h2 : ∀ a ∈ Finset.univ.filter fun i => row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S, a = i := by
          intro a ha
          obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 ha
          exact (only q hq a h3 (hone _ (mem_nbhd.2 ⟨q, hq, mem_srcs.2 ⟨a, h3, h4, rfl⟩⟩))).1
        exact hab ((h2 a ha).trans (h2 b hb).symm)
      · exact ih _ (Finset.erase_ssubset hq) hne' (fun q' hq' => hE q' (Finset.mem_of_mem_erase hq')) hcard'

end Walks

end Paper4
