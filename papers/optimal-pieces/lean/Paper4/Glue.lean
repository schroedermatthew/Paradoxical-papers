import Paper4.Matching
import Mathlib.Basic.Finite.Sum

/-!
# Paper 4: putting matchings together (Sections 5.5 and 5.6)

The construction treats the outer part of the ball, the center and some reserved sets separately. Here we put the parts
together. We also transfer graphs and partitions between a space and an invariant subset.
-/

namespace Paper4

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z]

section Union

variable {S S' : Set Z} {T T' : J → Set Z} {row : ι → J} {s : ι → Γ} {P P' : ι → Set Z}

/-- Two matchings with disjoint sources and disjoint targets. -/
theorem IsRowMatching.union (h : IsRowMatching S T row s P) (h' : IsRowMatching S' T' row s P')
    (hS : ∀ x ∈ S, x ∉ S') (hT : ∀ j, ∀ y ∈ T j, y ∉ T' j) :
    IsRowMatching (S ∪ S') (fun j => T j ∪ T' j) row s fun i => P i ∪ P' i where
  subset i x hx := hx.imp (fun hx => h.subset i hx) fun hx => h'.subset i hx
  source x hx := by
    rcases hx with hx | hx
    · obtain ⟨i, hi, hu⟩ := h.source x hx
      refine ⟨i, Or.inl hi, fun i' hi' => ?_⟩
      rcases hi' with hi' | hi'
      · exact hu i' hi'
      · exact absurd (h'.subset i' hi') (hS x hx)
    · obtain ⟨i, hi, hu⟩ := h'.source x hx
      refine ⟨i, Or.inr hi, fun i' hi' => ?_⟩
      rcases hi' with hi' | hi'
      · exact absurd hx (hS x (h.subset i' hi'))
      · exact hu i' hi'
  maps i x hx := hx.imp (h.maps i x) (h'.maps i x)
  target j y hy := by
    rcases hy with hy | hy
    · obtain ⟨i, ⟨hi, hi'⟩, hu⟩ := h.target j y hy
      refine ⟨i, ⟨hi, Or.inl hi'⟩, fun k hk => ?_⟩
      rcases hk.2 with hk' | hk'
      · exact hu k ⟨hk.1, hk'⟩
      · have h1 := h'.maps k _ hk'
        rw [smul_inv_smul, hk.1] at h1
        exact absurd h1 (hT j y hy)
    · obtain ⟨i, ⟨hi, hi'⟩, hu⟩ := h'.target j y hy
      refine ⟨i, ⟨hi, Or.inr hi'⟩, fun k hk => ?_⟩
      rcases hk.2 with hk' | hk'
      · have h1 := h.maps k _ hk'
        rw [smul_inv_smul, hk.1] at h1
        exact absurd hy (hT j y h1)
      · exact hu k ⟨hk.1, hk'⟩

/-- More labels and more rows. -/
theorem IsRowMatching.extend {ι₁ J₁ : Type*} {T₁ : J₁ → Set Z} {row₁ : ι₁ → J₁} {s₁ : ι₁ → Γ} {P₁ : ι₁ → Set Z}
    (h : IsRowMatching S T₁ row₁ s₁ P₁) {e : ι₁ → ι} {f : J₁ → J}
    (hf : Function.Injective f) (hrow : ∀ i, row (e i) = f (row₁ i)) (hs : ∀ i, s (e i) = s₁ i) :
    IsRowMatching S (fun j => {y | ∃ j₁, f j₁ = j ∧ y ∈ T₁ j₁}) row s fun i => {x | ∃ i₁, e i₁ = i ∧ x ∈ P₁ i₁} where
  subset i x hx := by
    obtain ⟨i₁, _, hx⟩ := hx
    exact h.subset i₁ hx
  source x hx := by
    obtain ⟨i₁, hi, hu⟩ := h.source x hx
    refine ⟨e i₁, ⟨i₁, rfl, hi⟩, ?_⟩
    rintro i ⟨i₂, rfl, hi₂⟩
    rw [hu i₂ hi₂]
  maps i x hx := by
    obtain ⟨i₁, rfl, hx⟩ := hx
    exact ⟨row₁ i₁, (hrow i₁).symm, by rw [hs]; exact h.maps i₁ x hx⟩
  target j y hy := by
    obtain ⟨j₁, rfl, hy⟩ := hy
    obtain ⟨i₁, ⟨hi, hi'⟩, hu⟩ := h.target j₁ y hy
    refine ⟨e i₁, ⟨by rw [hrow, hi], i₁, rfl, by rw [hs]; exact hi'⟩, ?_⟩
    rintro i ⟨h1, i₂, rfl, hi₂⟩
    rw [hrow] at h1
    rw [hs] at hi₂
    rw [hu i₂ ⟨hf h1, hi₂⟩]

/-- One label in each of several rows. -/
theorem isRowMatching_family {κ : Type*} {A B : κ → Set Z} {s : κ → Γ} (hA : ∀ k k' x, x ∈ A k → x ∈ A k' → k = k')
    (hB : ∀ k y, y ∈ B k ↔ (s k)⁻¹ • y ∈ A k) : IsRowMatching {x | ∃ k, x ∈ A k} B id s A where
  subset k _ hx := ⟨k, hx⟩
  source x hx := by
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, hk, fun k' hk' => hA k' k x hk' hk⟩
  maps k x hx := by
    rw [id, hB, inv_smul_smul]
    exact hx
  target k y hy := ⟨k, ⟨rfl, (hB k y).1 hy⟩, fun _ hk' => hk'.1⟩

/-- One label. -/
theorem isRowMatching_single (i₀ : ι) (A : Set Z) :
    IsRowMatching A (fun j => {y | row i₀ = j ∧ (s i₀)⁻¹ • y ∈ A}) row s fun i => {x | i₀ = i ∧ x ∈ A} where
  subset _ _ hx := hx.2
  source x hx := ⟨i₀, ⟨rfl, hx⟩, fun _ hi => hi.1.symm⟩
  maps i x hx := by
    obtain ⟨rfl, hx⟩ := hx
    exact ⟨rfl, by rw [inv_smul_smul]; exact hx⟩
  target j y hy := by
    obtain ⟨rfl, hy⟩ := hy
    exact ⟨i₀, ⟨rfl, rfl, hy⟩, fun _ hi => hi.2.1.symm⟩

theorem IsRowMatching.congr (h : IsRowMatching S T row s P) (hS : S = S') (hT : ∀ j, T j = T' j) :
    IsRowMatching S' T' row s P := by
  have h1 : T = T' := funext hT
  rw [← hS, ← h1]
  exact h

end Union

section Transfer

variable {Z' Γ' : Type*} [Group Γ'] [MulAction Γ' Z'] {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ}
  {s' : ι → Γ'} {a : ℝ}

/-- **Restriction of an expanding graph** to an invariant subset. -/
theorem Expands.comap (h : Expands S T row s a) {f : Z' → Z} (hf : Function.Injective f)
    (hs : ∀ i x, f (s' i • x) = s i • f x) : Expands (f ⁻¹' S) (fun j => f ⁻¹' T j) row s' a := by
  classical
  have hs' : ∀ i x, f ((s' i)⁻¹ • x) = (s i)⁻¹ • f x := fun i x => by
    rw [eq_inv_smul_iff, ← hs, smul_inv_smul]
  constructor
  · intro E Y hE hY
    have h1 := h.source (E.image f) (Y.image fun q => (q.1, f q.2)) (fun x hx => by
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact hE x' hx') fun x hx i hi => by
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
        rw [← hs] at hi ⊢
        exact Finset.mem_image.2 ⟨_, hY x' hx' i hi, rfl⟩
    rw [Finset.card_image_of_injective _ hf] at h1
    refine h1.trans ?_
    exact_mod_cast Finset.card_image_le
  · intro F X hF hX
    have h1 := h.target (F.image fun q => (q.1, f q.2)) (X.image f) (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact hF q' hq') fun q hq i hi hi' => by
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
        change (s i)⁻¹ • f q'.2 ∈ S at hi'
        change (s i)⁻¹ • f q'.2 ∈ X.image f
        rw [← hs'] at hi' ⊢
        exact Finset.mem_image_of_mem _ (hX q' hq' i hi hi')
    have h2 : (F.image fun q => (q.1, f q.2)).card = F.card := by
      refine Finset.card_image_of_injective _ fun q q' e => ?_
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 (hf e2)
    rw [h2] at h1
    refine h1.trans ?_
    exact_mod_cast Finset.card_image_le

/-- Partitions of an invariant subset, seen in the whole space. -/
theorem IsSolution.map {B : Set Z'} {P : ι → Set Z'} (h : IsSolution B row s' P) {f : Z' → Z}
    (hf : Function.Injective f) (hs : ∀ i x, f (s' i • x) = s i • f x) :
    IsSolution (f '' B) row s fun i => f '' P i := by
  have hs' : ∀ i x, f ((s' i)⁻¹ • x) = (s i)⁻¹ • f x := fun i x => by
    rw [eq_inv_smul_iff, ← hs, smul_inv_smul]
  refine ⟨⟨fun i => Set.image_mono (h.subset i), ?_, ?_, ?_⟩, ?_⟩
  · rintro _ i i' ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    rw [hf e] at hx'
    exact h.disjoint x i i' hx hx'
  · rintro i _ ⟨x, hx, rfl⟩
    exact ⟨_, h.maps i x hx, hs i x⟩
  · rintro j _ ⟨y, hy, rfl⟩
    obtain ⟨i, ⟨hi, hi'⟩, hu⟩ := h.target j y hy
    refine ⟨i, ⟨hi, _, hi', hs' i y⟩, ?_⟩
    rintro k ⟨hk, x, hx, e⟩
    rw [← hs'] at e
    rw [hf e] at hx
    exact hu k ⟨hk, hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := h.cover x hx
    exact ⟨i, x, hi, rfl⟩

/-- The graph depends only on the maps. -/
theorem Expands.congr_smul {Γ₂ : Type*} [Group Γ₂] [MulAction Γ₂ Z] {s₂ : ι → Γ₂} (h : Expands S T row s a)
    (hs : ∀ i (x : Z), s₂ i • x = s i • x) : Expands S T row s₂ a :=
  h.comap (f := id) Function.injective_id hs

end Transfer

section Assemble

variable [DecidableEq J] {j₀ : J}

/-- The labels of the construction: the identity, `b` and `t` for row zero, three rotations for each of the other rows, and
one translation for each of these rows except for `j₀`. -/
abbrev Label (J : Type*) (j₀ : J) := (Fin 3 ⊕ (J × Fin 3)) ⊕ {j : J // j ≠ j₀}

/-- The row of a label. Row zero is `none`. -/
def labelRow (j₀ : J) : Label J j₀ → Option J :=
  Sum.elim (Sum.elim (fun _ => none) fun p => some p.1) fun j => some j.1

/-- The parts of the construction. The outer part of the ball `U` is matched in all rows. The set `C` at the center is
matched in the rows other than zero, except for the smaller set `C'`. This set comes from itself in row `j₀` and from the sets
`H j` in the other rows. In row zero the cap set `R` goes to itself, and `C` comes from a set outside of `R` and `C`. -/
structure Parts (U R C C' : Set Z) (H : {j : J // j ≠ j₀} → Set Z) (s : Label J j₀ → Γ) : Prop where
  RU : R ⊆ U
  RC : ∀ x ∈ R, x ∉ C
  CU : C ⊆ U
  CC : C' ⊆ C
  HC : ∀ j, H j ⊆ C \ C'
  HH : ∀ j j' x, x ∈ H j → x ∈ H j' → j = j'
  zU : ∀ x, s (Sum.inl (Sum.inl 2)) • x ∈ C → x ∈ U
  zR : ∀ x, s (Sum.inl (Sum.inl 2)) • x ∈ C → x ∉ R
  zC : ∀ x, s (Sum.inl (Sum.inl 2)) • x ∈ C → x ∉ C
  one : ∀ x : Z, s (Sum.inl (Sum.inl 0)) • x = x
  rot : ∀ x, (s (Sum.inl (Sum.inr (j₀, 0))))⁻¹ • x ∈ C' ↔ x ∈ C'
  tr : ∀ j x, x ∈ C' ↔ (s (Sum.inr j))⁻¹ • x ∈ H j

/-- The sources of the outer part. -/
def outerSources (U R C : Set Z) (s : Label J j₀ → Γ) : Set Z :=
  {x | x ∈ U ∧ x ∉ R ∧ x ∉ C ∧ s (Sum.inl (Sum.inl 2)) • x ∉ C}

/-- The targets of the outer part. -/
def outerTargets (U R C : Set Z) (o : Option J) : Set Z := {x | x ∈ U ∧ x ∉ C ∧ (o = none → x ∉ R)}

/-- The sources of the inner part. -/
def innerSources (C C' : Set Z) (H : {j : J // j ≠ j₀} → Set Z) : Set Z := (C \ C') \ {x | ∃ j, x ∈ H j}

/-- The pieces, put together from the two matchings. -/
def assembled (R C C' : Set Z) (H : {j : J // j ≠ j₀} → Set Z) (s : Label J j₀ → Γ)
    (P₁ : Fin 3 ⊕ (J × Fin 3) → Set Z) (P₂ : J × Fin 3 → Set Z) (i : Label J j₀) : Set Z :=
  ((((({x | ∃ i₁, Sum.inl i₁ = i ∧ x ∈ P₁ i₁} ∪ {x | ∃ p, Sum.inl (Sum.inr p) = i ∧ x ∈ P₂ p}) ∪
    {x | Sum.inl (Sum.inl 0) = i ∧ x ∈ R}) ∪
    {x | Sum.inl (Sum.inl 2) = i ∧ x ∈ {x | s (Sum.inl (Sum.inl 2)) • x ∈ C}}) ∪
    {x | Sum.inl (Sum.inr (j₀, 0)) = i ∧ x ∈ C'}) ∪ {x | ∃ j, Sum.inr j = i ∧ x ∈ H j})

/-- **The parts of the construction form a solution.** -/
theorem Parts.isSolution {U R C C' : Set Z} {H : {j : J // j ≠ j₀} → Set Z} {s : Label J j₀ → Γ}
    (h : Parts U R C C' H s) {P₁ : Fin 3 ⊕ (J × Fin 3) → Set Z} {P₂ : J × Fin 3 → Set Z}
    (h₁ : IsRowMatching (outerSources U R C s) (outerTargets U R C) (fun i => labelRow j₀ (Sum.inl i))
      (fun i => s (Sum.inl i)) P₁)
    (h₂ : IsRowMatching (innerSources C C' H) (fun _ : J => C \ C') Prod.fst (fun p => s (Sum.inl (Sum.inr p))) P₂) :
    IsSolution U (labelRow j₀) s (assembled R C C' H s P₁ P₂) := by
  obtain ⟨hRU, hRC, hCU, hCC, hHC, hH, h0U, h0R, h0C, hid, hrot, htr⟩ := h
  have m1 := h₁.extend (e := (Sum.inl : _ → Label J j₀)) (row := labelRow j₀) (s := s) (f := id)
    Function.injective_id (fun _ => rfl) fun _ => rfl
  have m2 := h₂.extend (e := fun p => (Sum.inl (Sum.inr p) : Label J j₀)) (row := labelRow j₀) (s := s) (f := some)
    (Option.some_injective J) (fun _ => rfl) fun _ => rfl
  have m3 := isRowMatching_single (row := labelRow j₀) (s := s) (Sum.inl (Sum.inl 0)) R
  have m4 := isRowMatching_single (row := labelRow j₀) (s := s) (Sum.inl (Sum.inl 2))
    {x | s (Sum.inl (Sum.inl 2)) • x ∈ C}
  have m5 := isRowMatching_single (row := labelRow j₀) (s := s) (Sum.inl (Sum.inr (j₀, 0))) C'
  have m6 := (isRowMatching_family (s := fun j => s (Sum.inr j)) (B := fun _ => C') hH htr).extend
    (e := (Sum.inr : _ → Label J j₀)) (row := labelRow j₀) (s := s) (f := fun j => some j.1)
    (fun j j' e => Subtype.ext (Option.some_injective J e)) (fun _ => rfl) fun _ => rfl
  have hid' : ∀ y : Z, (s (Sum.inl (Sum.inl 0)))⁻¹ • y = y := fun y => by rw [inv_smul_eq_iff, hid]
  have n2 := m1.union m2 (fun x hx hx' => hx.2.2.1 hx'.1.1) (by
    rintro o y ⟨_, rfl, h1⟩ ⟨_, _, h2⟩
    exact h1.2.1 h2.1)
  have n3 := n2.union m3 (by
    rintro x (hx | hx) hx'
    · exact hx.2.1 hx'
    · exact hRC x hx' hx.1.1) (by
    rintro o y (⟨_, rfl, h1⟩ | ⟨_, rfl, _⟩) ⟨h2, h3⟩
    · rw [hid'] at h3
      exact h1.2.2 h2.symm h3
    · exact Option.some_ne_none _ h2.symm)
  have n4 := n3.union m4 (by
    rintro x ((hx | hx) | hx) hx'
    · exact hx.2.2.2 hx'
    · exact h0C x hx' hx.1.1
    · exact h0R x hx' hx) (by
    rintro o y ((⟨_, rfl, h1⟩ | ⟨_, rfl, _⟩) | ⟨rfl, h1⟩) ⟨h2, h3⟩
    · rw [Set.mem_setOf_eq, smul_inv_smul] at h3
      exact h1.2.1 h3
    · exact Option.some_ne_none _ h2.symm
    · rw [Set.mem_setOf_eq, smul_inv_smul] at h3
      rw [hid'] at h1
      exact hRC y h1 h3)
  have n5 := n4.union m5 (by
    rintro x (((hx | hx) | hx) | hx) hx'
    · exact hx.2.2.1 (hCC hx')
    · exact hx.1.2 hx'
    · exact hRC x hx (hCC hx')
    · exact h0C x hx (hCC hx')) (by
    rintro o y (((⟨_, rfl, h1⟩ | ⟨_, _, h1⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) ⟨h2, h3⟩
    · exact h1.2.1 (hCC ((hrot y).1 h3))
    · exact h1.2 ((hrot y).1 h3)
    · exact Option.some_ne_none _ (h2.trans h1.symm)
    · exact Option.some_ne_none _ (h2.trans h1.symm))
  have n6 := n5.union m6 (by
    rintro x ((((hx | hx) | hx) | hx) | hx) ⟨j, hx'⟩
    · exact hx.2.2.1 (hHC j hx').1
    · exact hx.2 ⟨j, hx'⟩
    · exact hRC x hx (hHC j hx').1
    · exact h0C x hx (hHC j hx').1
    · exact (hHC j hx').2 hx) (by
    rintro o y ((((⟨_, rfl, h1⟩ | ⟨_, _, h1⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) ⟨j, h2, h3⟩
    · exact h1.2.1 (hCC h3)
    · exact h1.2 h3
    · exact Option.some_ne_none _ (h2.trans h1.symm)
    · exact Option.some_ne_none _ (h2.trans h1.symm)
    · exact j.2 (Option.some_injective J (h1.trans h2.symm)).symm)
  refine (n6.congr (S' := U) (T' := fun _ => U) ?_ ?_).isSolution
  · ext x
    constructor
    · rintro ((((hx | hx) | hx) | hx) | ⟨j, hx⟩)
      · rcases hx with hx | hx
        · exact hx.1
        · exact hCU hx.1.1
      · exact hRU hx
      · exact h0U x hx
      · exact hCU (hCC hx)
      · exact hCU (hHC j hx).1
    · intro hx
      by_cases h1 : x ∈ C
      · by_cases h2 : x ∈ C'
        · exact Or.inl (Or.inr h2)
        · by_cases h3 : ∃ j, x ∈ H j
          · exact Or.inr h3
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))
      · by_cases h2 : x ∈ R
        · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
        · by_cases h3 : s (Sum.inl (Sum.inl 2)) • x ∈ C
          · exact Or.inl (Or.inl (Or.inr h3))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, h2, h1, h3⟩))))
  · intro o
    ext y
    constructor
    · rintro ((((hy | hy) | hy) | hy) | ⟨j, _, hy⟩)
      · rcases hy with ⟨_, _, hy⟩ | ⟨_, _, hy⟩
        · exact hy.1
        · exact hCU hy.1
      · obtain ⟨_, hy⟩ := hy
        rw [hid'] at hy
        exact hRU hy
      · obtain ⟨_, hy⟩ := hy
        rw [Set.mem_setOf_eq, smul_inv_smul] at hy
        exact hCU hy
      · exact hCU (hCC ((hrot y).1 hy.2))
      · exact hCU (hCC hy)
    · intro hy
      by_cases h1 : y ∈ C
      · rcases o with _ | j
        · refine Or.inl (Or.inl (Or.inr ⟨rfl, ?_⟩))
          rw [Set.mem_setOf_eq, smul_inv_smul]
          exact h1
        · by_cases h2 : y ∈ C'
          · by_cases h3 : j = j₀
            · subst h3
              exact Or.inl (Or.inr ⟨rfl, (hrot y).2 h2⟩)
            · exact Or.inr ⟨⟨j, h3⟩, rfl, h2⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl, h1, h2⟩))))
      · by_cases h2 : o = none ∧ y ∈ R
        · obtain ⟨rfl, h2⟩ := h2
          refine Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, ?_⟩)))
          rw [hid']
          exact h2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨o, rfl, hy, h1, fun h3 h4 => h2 ⟨h3, h4⟩⟩))))

/-- The parts can be restricted to an invariant subset. -/
theorem Parts.comap {U R C C' : Set Z} {H : {j : J // j ≠ j₀} → Set Z} {s : Label J j₀ → Γ}
    (h : Parts U R C C' H s) {Z' : Type*} [MulAction Γ Z'] {f : Z' → Z} (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
    (hinj : Function.Injective f) :
    Parts (f ⁻¹' U) (f ⁻¹' R) (f ⁻¹' C) (f ⁻¹' C') (fun j => f ⁻¹' H j) s where
  RU := fun x hx => h.RU hx
  RC := fun x hx => h.RC (f x) hx
  CU := fun x hx => h.CU hx
  CC := fun x hx => h.CC hx
  HC := fun j x hx => h.HC j hx
  HH := fun j j' x hx hx' => h.HH j j' (f x) hx hx'
  zU := fun x hx => h.zU (f x) (by rw [← hf]; exact hx)
  zR := fun x hx => h.zR (f x) (by rw [← hf]; exact hx)
  zC := fun x hx => h.zC (f x) (by rw [← hf]; exact hx)
  one := fun x => hinj (by rw [hf, h.one])
  rot := fun x => by rw [Set.mem_preimage, hf]; exact h.rot (f x)
  tr := fun j x => by
    rw [Set.mem_preimage, Set.mem_preimage, hf]
    exact h.tr j (f x)

theorem isClopen_const_and [TopologicalSpace Z] {A : Set Z} (hA : IsClopen A) (c : Prop) :
    IsClopen {x | c ∧ x ∈ A} := by
  by_cases hc : c
  · simpa [hc] using hA
  · simpa [hc] using isClopen_empty

theorem isClopen_exists_and [TopologicalSpace Z] {κ : Type*} [Finite κ] {A : κ → Set Z} (hA : ∀ k, IsClopen (A k))
    (c : κ → Prop) : IsClopen {x | ∃ k, c k ∧ x ∈ A k} := by
  have h : {x | ∃ k, c k ∧ x ∈ A k} = ⋃ k, {x | c k ∧ x ∈ A k} := by
    ext x
    simp
  rw [h]
  exact isClopen_iUnion_of_finite fun k => isClopen_const_and (hA k) (c k)

theorem isClopen_assembled [TopologicalSpace Z] [ContinuousConstSMul Γ Z] [Finite J] {R C C' : Set Z}
    {H : {j : J // j ≠ j₀} → Set Z} {s : Label J j₀ → Γ} {P₁ : Fin 3 ⊕ (J × Fin 3) → Set Z} {P₂ : J × Fin 3 → Set Z}
    (hR : IsClopen R) (hC : IsClopen C) (hC' : IsClopen C') (hH : ∀ j, IsClopen (H j)) (h₁ : ∀ i, IsClopen (P₁ i))
    (h₂ : ∀ i, IsClopen (P₂ i)) (i : Label J j₀) : IsClopen (assembled R C C' H s P₁ P₂ i) :=
  (((((isClopen_exists_and h₁ _).union (isClopen_exists_and h₂ _)).union (isClopen_const_and hR _)).union
    (isClopen_const_and (hC.preimage (continuous_const_smul _)) _)).union (isClopen_const_and hC' _)).union
    (isClopen_exists_and hH _)

end Assemble

end Paper4
