import Paper1.Copies
import Paper1.Presentations
import Paper1.Theorem91

/-!
# Paper 1: Corollary 9.3, the number of pieces

A finite list of allowed pairs `(s i, t i)` of a move and an output tag works on a space `Z` if some
pieces `P i` satisfy `IsCopies s t P`. For an action with the property in Theorem 9.1 a list works on `X`
with clopen pieces exactly when it works on the group with arbitrary pieces. In a list a pair may occur several
times, but pieces with the same pair can be combined (`IsCopies.isDecomposition`). So the least numbers of pieces
in the decompositions of Section 8.1 agree.
-/

namespace Paper1

open Topology TopologicalSpace

/-! ### Pieces that make copies -/

section Copies

variable {Γ Z ι κ J : Type*} [Group Γ] [MulAction Γ Z]

/-- **Pieces that make copies** (Sections 8.1 and 9.3). The element `s i` moves the piece `P i` to the
copy with the tag `t i`. Each point lies in exactly one piece, and each point of each copy receives
exactly one arrival. The pieces may be empty. -/
structure IsCopies (s : ι → Γ) (t : ι → J) (P : ι → Set Z) : Prop where
  source : ∀ x, ∃! i, x ∈ P i
  target : ∀ j z, ∃! i, t i = j ∧ z ∈ (fun x => s i • x) '' P i

/-- A decomposition into copies as in Section 8.1 is the case with one piece for each pair of a move in
`S` and a tag. -/
theorem isDecomposition_iff_isCopies {S : Finset Γ} {P : Γ → J → Set Z} : IsDecomposition S P ↔
    IsCopies (fun i : S × J => (i.1 : Γ)) (fun i => i.2) fun i => P i.1 i.2 := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun j z => ?_⟩
    · obtain ⟨p, ⟨hp, hx⟩, hu⟩ := h.source x
      refine ⟨(⟨p.1, hp⟩, p.2), hx, fun q hq => ?_⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hu (q.1, q.2) ⟨q.1.2, hq⟩)
      exact Prod.ext (Subtype.ext h1) h2
    · obtain ⟨s, ⟨hs, hz⟩, hu⟩ := h.target j z
      refine ⟨(⟨s, hs⟩, j), ⟨rfl, hz⟩, ?_⟩
      rintro ⟨s', j'⟩ ⟨rfl, hz'⟩
      exact Prod.ext (Subtype.ext (hu s' ⟨s'.2, hz'⟩)) rfl
  · intro h
    refine ⟨fun x => ?_, fun j z => ?_⟩
    · obtain ⟨q, hq, hu⟩ := h.source x
      refine ⟨(q.1, q.2), ⟨q.1.2, hq⟩, ?_⟩
      rintro ⟨s, j⟩ ⟨hs, hx⟩
      have h1 := hu (⟨s, hs⟩, j) hx
      rw [← h1]
    · obtain ⟨⟨s, j'⟩, ⟨rfl, hz⟩, hu⟩ := h.target j z
      refine ⟨s, ⟨s.2, hz⟩, ?_⟩
      rintro s' ⟨hs', hz'⟩
      exact congrArg (fun q : S × J => (q.1 : Γ)) (hu (⟨s', hs'⟩, j') ⟨rfl, hz'⟩)

/-- **Pieces with the same pair can be combined** (proof of Corollary 9.3). The union of the pieces with the move `g`
and the tag `j` is the piece for the pair `(g, j)` of a decomposition as in Section 8.1. -/
theorem IsCopies.isDecomposition [Fintype ι] [DecidableEq Γ] {s : ι → Γ} {t : ι → J} {P : ι → Set Z}
    (h : IsCopies s t P) :
    IsDecomposition (Finset.univ.image s) fun g j => ⋃ i ∈ {i | s i = g ∧ t i = j}, P i where
  source x := by
    obtain ⟨i, hi, hu⟩ := h.source x
    refine ⟨(s i, t i), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Set.mem_iUnion₂.2 ⟨i, ⟨rfl, rfl⟩, hi⟩⟩, ?_⟩
    rintro ⟨g, j⟩ ⟨_, hx⟩
    obtain ⟨i', ⟨rfl, rfl⟩, hi'⟩ := Set.mem_iUnion₂.1 hx
    rw [hu i' hi']
  target j z := by
    obtain ⟨i, ⟨rfl, x, hx, hz⟩, hu⟩ := h.target j z
    refine ⟨s i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), x,
      Set.mem_iUnion₂.2 ⟨i, ⟨rfl, rfl⟩, hx⟩, hz⟩, ?_⟩
    rintro g ⟨_, y, hy, hyz⟩
    obtain ⟨i', ⟨rfl, hj⟩, hi'⟩ := Set.mem_iUnion₂.1 hy
    rw [hu i' ⟨hj, y, hi', hyz⟩]

/-- Inverse images under an equivariant map. The first group may map to the second one. -/
theorem IsCopies.comap {Γ' Z' : Type*} [Group Γ'] [MulAction Γ' Z'] (φ : Γ' →* Γ) {f : Z → Z'}
    (hf : ∀ g z, f (φ g • z) = g • f z) {s : ι → Γ'} {t : ι → J} {P : ι → Set Z'}
    (h : IsCopies s t P) : IsCopies (fun i => φ (s i)) t fun i => f ⁻¹' P i where
  source x := h.source (f x)
  target j z := by
    have key : ∀ i, z ∈ (fun x => φ (s i) • x) '' (f ⁻¹' P i) ↔ f z ∈ (fun x => s i • x) '' P i := by
      intro i
      rw [mem_translate, mem_translate, Set.mem_preimage, ← map_inv, hf]
    simpa only [key] using h.target j (f z)

/-- Empty pieces can be left out. -/
theorem IsCopies.restrict {s : ι → Γ} {t : ι → J} {P : ι → Set Z} (h : IsCopies s t P) {e : κ → ι}
    (he : Function.Injective e) (hne : ∀ i, (P i).Nonempty → ∃ k, e k = i) :
    IsCopies (fun k => s (e k)) (fun k => t (e k)) fun k => P (e k) where
  source x := by
    obtain ⟨i, hi, hu⟩ := h.source x
    obtain ⟨k, rfl⟩ := hne i ⟨x, hi⟩
    exact ⟨k, hi, fun k' hk' => he (hu _ hk')⟩
  target j z := by
    obtain ⟨i, ⟨hi, x, hx, hz⟩, hu⟩ := h.target j z
    obtain ⟨k, rfl⟩ := hne i ⟨x, hx⟩
    exact ⟨k, ⟨hi, x, hx, hz⟩, fun k' hk' => he (hu _ hk')⟩

instance [Finite J] : Finite (Sheet J) := inferInstanceAs (Finite (Option J))

/-- The equations of the two partitions are the system of a matching. The label `i` goes from the source
copy to the copy with the tag `t i`. -/
theorem solves_iff_isCopies [Fintype ι] [Fintype (Sheet J)] {s : ι → Γ} {t : ι → J} {P : ι → Set Z} :
    Solves (Presentation.matchingSystem (fun _ : ι => (Sheet.source : Sheet J))
      (fun i => Sheet.target (t i)) s) (fun _ => Set.univ) P ↔ IsCopies s t P := by
  rw [Presentation.solves_matchingSystem]
  constructor
  · rintro ⟨_, h2, h3⟩
    refine ⟨fun x => ?_, fun j z => ?_⟩
    · obtain ⟨⟨i, _ | _⟩, hi, hx⟩ := h3 Sheet.source x trivial
      · exact absurd hi (Sheet.target_ne _)
      · refine ⟨i, hx, fun i' hi' => ?_⟩
        by_contra hne
        exact h2 (i', true) (i, true) (fun e => hne (congrArg Prod.fst e)) rfl x hi' hx
    · obtain ⟨⟨i, _ | _⟩, hi, hx⟩ := h3 (Sheet.target j) z trivial
      · have hj : t i = j := Sheet.target_inj hi
        refine ⟨i, ⟨hj, hx⟩, ?_⟩
        rintro i' ⟨hi', hx'⟩
        by_contra hne
        exact h2 (i', false) (i, false) (fun e => hne (congrArg Prod.fst e))
          (congrArg Sheet.target (hi'.trans hj.symm)) z hx' hx
      · exact absurd hi.symm (Sheet.target_ne _)
  · intro h
    refine ⟨fun _ => Set.subset_univ _, ?_, fun j z _ => ?_⟩
    · rintro ⟨i, _ | _⟩ ⟨i', _ | _⟩ hne hc z hz hz'
      · have e : t i = t i' := Sheet.target_inj hc
        exact hne (Prod.ext ((h.target (t i') z).unique ⟨e, hz⟩ ⟨rfl, hz'⟩) rfl)
      · exact Sheet.target_ne _ hc
      · exact Sheet.target_ne _ hc.symm
      · exact hne (Prod.ext ((h.source z).unique hz hz') rfl)
    · obtain rfl | ⟨k, rfl⟩ := Sheet.eq_source_or j
      · obtain ⟨i, hi, _⟩ := h.source z
        exact ⟨(i, true), rfl, hi⟩
      · obtain ⟨i, ⟨hi, hz⟩, _⟩ := h.target k z
        exact ⟨(i, false), congrArg Sheet.target hi, hz⟩

end Copies

/-! ### Corollary 9.3 for a list of allowed pairs -/

/-- **Corollary 9.3, for a finite list of allowed pairs.** The action `α` on a Cantor space has the
property in Theorem 9.1, so it can be any action in the dense `G_δ` there. A finite list of pairs
`(s i, t i)` of a move and an output tag works on `X` with clopen pieces exactly when it works on the
group with arbitrary pieces. Pieces may be empty.

For the second direction the pieces of the group are pulled back to the product `X × Γ`, which maps to `X`
by the first projection. -/
theorem corollary93 {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X] [IsCantor X]
    {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α) {ι J : Type*} [Finite ι] [Finite J] (s : ι → Γ)
    (t : ι → J) : (∃ P : ι → Set α.Space, (∀ i, IsClopen (P i)) ∧ IsCopies s t P) ↔
      ∃ P : ι → Set Γ, IsCopies s t P := by
  constructor
  · rintro ⟨P, _, hP⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty α.Space)
    exact ⟨_, hP.comap (MonoidHom.id Γ) (f := fun g : Γ => g • x) fun g k => mul_smul g k x⟩
  · rintro ⟨P, hP⟩
    haveI := Fintype.ofFinite ι
    haveI := Fintype.ofFinite (Sheet J)
    have h1 := (solves_iff_isCopies.2 hP).preimage (s := (Prod.snd : α.Space × Γ → Γ)) fun _ _ => rfl
    obtain ⟨Q, hQ, hs⟩ := h.of_dense (c := fun _ => Set.univ) (fun _ => isClopen_univ)
      (j := MulActionHom.fst Γ α.Space Γ) Prod.fst_surjective.denseRange h1
    exact ⟨Q, hQ, solves_iff_isCopies.1 hs⟩

/-! ### The least number of pieces -/

section Number

variable {Z Z' : Type*}

/-- **The least number of nonempty pieces** in a decomposition of `Z` into `m` copies as in Section 8.1, with one
piece from the family `𝒜` for each pair of a move and an output tag. It is `⊤` if there is no such
decomposition. For the clopen subsets of `X` this is `p_m(X)`, and for all subsets of the group it is `t_m(Γ)`. -/
noncomputable def pieceNumber (Γ : Type*) [Group Γ] [MulAction Γ Z] (𝒜 : Set (Set Z)) (m : ℕ) : ℕ∞ :=
  ⨅ (S : Finset Γ) (P : Γ → Fin m → Set Z) (_ : IsDecomposition S P ∧ ∀ s j, P s j ∈ 𝒜),
    (Nat.card {p : S × Fin m // (P p.1 p.2).Nonempty} : ℕ∞)

/-- A list of `n` nonempty pieces from the family `𝒜` makes `m` copies of `Z`. A pair of a move and a tag may
occur several times in the list. -/
def MakesCopies (Γ : Type*) [Group Γ] [MulAction Γ Z] (𝒜 : Set (Set Z)) (m n : ℕ) : Prop :=
  ∃ (s : Fin n → Γ) (t : Fin n → Fin m) (P : Fin n → Set Z),
    (∀ i, P i ∈ 𝒜 ∧ (P i).Nonempty) ∧ IsCopies s t P

variable {Γ : Type*} [Group Γ] [MulAction Γ Z] [MulAction Γ Z'] {𝒜 : Set (Set Z)} {m : ℕ}

/-- The nonempty pieces of a decomposition form such a list. -/
theorem IsDecomposition.makesCopies {S : Finset Γ} {P : Γ → Fin m → Set Z} (h : IsDecomposition S P)
    (hP : ∀ s j, P s j ∈ 𝒜) :
    MakesCopies Γ 𝒜 m (Nat.card {p : S × Fin m // (P p.1 p.2).Nonempty}) := by
  let e : Fin (Nat.card {p : S × Fin m // (P p.1 p.2).Nonempty}) ≃
      {p : S × Fin m // (P p.1 p.2).Nonempty} := (Finite.equivFin _).symm
  exact ⟨fun k => (e k).1.1, fun k => (e k).1.2, fun k => P (e k).1.1 (e k).1.2, fun k => ⟨hP _ _, (e k).2⟩,
    (isDecomposition_iff_isCopies.1 h).restrict (Subtype.val_injective.comp e.injective) fun p hp =>
      ⟨e.symm ⟨p, hp⟩, congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩⟩

/-- A bound for the lengths of these lists is a bound for the number of pieces. -/
theorem le_pieceNumber {b : ℕ∞} (h : ∀ n, MakesCopies Γ 𝒜 m n → b ≤ n) : b ≤ pieceNumber Γ 𝒜 m :=
  le_iInf₂ fun _ _ => le_iInf fun hP => h _ (hP.1.makesCopies hP.2)

/-- **The length of any finite list is an upper bound**, because pieces with the same pair can be combined. The
list may contain empty pieces. The family `𝒜` has to be closed under finite unions. -/
theorem pieceNumber_le {ι : Type*} [Finite ι] (h0 : ∅ ∈ 𝒜) (hU : ∀ E ∈ 𝒜, ∀ F ∈ 𝒜, E ∪ F ∈ 𝒜)
    {s : ι → Γ} {t : ι → Fin m} {P : ι → Set Z} (h : IsCopies s t P) (hP : ∀ i, P i ∈ 𝒜) :
    pieceNumber Γ 𝒜 m ≤ Nat.card ι := by
  classical
  haveI := Fintype.ofFinite ι
  have h1 : ∀ T : Finset ι, (⋃ i ∈ T, P i) ∈ 𝒜 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using h0
    | insert i T _ ih =>
      rw [Finset.set_biUnion_insert]
      exact hU _ (hP i) _ ih
  have h2 : ∀ g j, (⋃ i ∈ {i | s i = g ∧ t i = j}, P i) ∈ 𝒜 := by
    intro g j
    have h3 := h1 (Finset.univ.filter fun i => s i = g ∧ t i = j)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] using h3
  refine (iInf₂_le_of_le _ _ (iInf_le_of_le ⟨h.isDecomposition, h2⟩ le_rfl)).trans (Nat.cast_le.2 ?_)
  -- the pair of a nonempty piece occurs in the list
  refine Nat.card_le_card_of_injective (β := ι)
    (fun p => (Set.mem_iUnion₂.1 p.2.some_mem).choose) fun p q hpq => ?_
  obtain ⟨⟨hp1, hp2⟩, _⟩ := (Set.mem_iUnion₂.1 p.2.some_mem).choose_spec
  obtain ⟨⟨hq1, hq2⟩, _⟩ := (Set.mem_iUnion₂.1 q.2.some_mem).choose_spec
  have hpq : (Set.mem_iUnion₂.1 p.2.some_mem).choose = (Set.mem_iUnion₂.1 q.2.some_mem).choose := hpq
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · rw [← hp1, ← hq1, hpq]
  · rw [← hp2, ← hq2, hpq]

/-- **The least length of a list** is the least number of pieces (proof of Corollary 9.3). Empty pieces can be left out,
and pieces with the same pair can be combined. -/
theorem pieceNumber_eq_iInf_lists (h0 : ∅ ∈ 𝒜) (hU : ∀ E ∈ 𝒜, ∀ F ∈ 𝒜, E ∪ F ∈ 𝒜) :
    pieceNumber Γ 𝒜 m = ⨅ (n : ℕ) (_ : MakesCopies Γ 𝒜 m n), (n : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun n hn => ?_) (le_pieceNumber fun n hn => iInf₂_le n hn)
  obtain ⟨s, t, P, hP, hc⟩ := hn
  have h1 := pieceNumber_le h0 hU hc fun i => (hP i).1
  rwa [Nat.card_fin] at h1

/-- If each list of pairs that works on `Z` also works on `Z'`, then `Z'` needs at most as many pieces. -/
theorem pieceNumber_le_of_lists {𝒜' : Set (Set Z')} (h0 : ∅ ∈ 𝒜') (hU : ∀ E ∈ 𝒜', ∀ F ∈ 𝒜', E ∪ F ∈ 𝒜')
    (h : ∀ (n : ℕ) (s : Fin n → Γ) (t : Fin n → Fin m), (∃ P : Fin n → Set Z, (∀ i, P i ∈ 𝒜) ∧
      IsCopies s t P) → ∃ P : Fin n → Set Z', (∀ i, P i ∈ 𝒜') ∧ IsCopies s t P) :
    pieceNumber Γ 𝒜' m ≤ pieceNumber Γ 𝒜 m := by
  refine le_pieceNumber fun n hn => ?_
  obtain ⟨s, t, P, hP, hc⟩ := hn
  obtain ⟨Q, hQ, hc'⟩ := h n s t ⟨P, fun i => (hP i).1, hc⟩
  have h1 := pieceNumber_le h0 hU hc' hQ
  rwa [Nat.card_fin] at h1

/-- **The group needs at most as many pieces as any set on which it acts** (first half of the proof of
Corollary 9.3). The pieces are pulled back along `g ↦ g • x` for a point `x`. -/
theorem pieceNumber_group_le [Nonempty Z] :
    pieceNumber Γ (Set.univ : Set (Set Γ)) m ≤ pieceNumber Γ 𝒜 m := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Z)
  refine pieceNumber_le_of_lists trivial (fun _ _ _ _ => trivial) fun n s t => ?_
  rintro ⟨P, _, hP⟩
  exact ⟨_, fun _ => trivial,
    hP.comap (MonoidHom.id Γ) (f := fun g : Γ => g • x) fun g k => mul_smul g k x⟩

/-- **Each of `m ≥ 2` copies uses at least two pieces** (Section 9.3, Example). If one piece alone filled a
copy, it would be the whole space, and no point would be left for another copy. -/
theorem MakesCopies.two_mul_le [Nonempty Z] {n : ℕ} (hm : 2 ≤ m) (h : MakesCopies Γ 𝒜 m n) :
    2 * m ≤ n := by
  classical
  obtain ⟨s, t, P, _, hc⟩ := h
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have h2 : ∀ j, 2 ≤ (Finset.univ.filter fun i => t i = j).card := by
    intro j
    obtain ⟨i, ⟨hi, _⟩, _⟩ := hc.target j z
    by_contra hlt
    have honly : ∀ i', t i' = j → i' = i := fun i' hi' =>
      Finset.card_le_one.1 (Nat.lt_succ_iff.1 (not_le.1 hlt)) i'
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    have hall : ∀ x, x ∈ P i := by
      intro x
      obtain ⟨i', ⟨hi', hx⟩, _⟩ := hc.target j (s i • x)
      rw [honly i' hi', mem_translate, inv_smul_smul] at hx
      exact hx
    obtain ⟨j', hj'⟩ : ∃ j' : Fin m, j' ≠ j := by
      haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
      exact exists_ne j
    obtain ⟨i', ⟨hi', x, hx, _⟩, _⟩ := hc.target j' z
    have h3 : i' = i := (hc.source x).unique hx (hall x)
    exact hj' (by rw [← hi', h3, hi])
  have h3 := Finset.card_eq_sum_card_fiberwise (f := t) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  rw [h3]
  calc 2 * m = ∑ _j : Fin m, 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => h2 j

end Number

/-- **Corollary 9.3 (the number of pieces).** For an action with the property in Theorem 9.1, so for any
action in the dense `G_δ` there, the least number of clopen pieces that make `m` copies of `X` is the
least number of arbitrary pieces that make `m` copies of the group. In the notation of the paper,
`p_m(X) = t_m(Γ)`. -/
theorem corollary93_pieces {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X] [IsCantor X]
    {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α) (m : ℕ) :
    pieceNumber Γ {E : Set α.Space | IsClopen E} m = pieceNumber Γ (Set.univ : Set (Set Γ)) m := by
  refine le_antisymm (pieceNumber_le_of_lists isClopen_empty (fun _ hE _ hF => IsClopen.union hE hF)
    fun n s t => ?_) pieceNumber_group_le
  rintro ⟨P, _, hP⟩
  exact (corollary93 h s t).2 ⟨P, hP⟩

end Paper1
