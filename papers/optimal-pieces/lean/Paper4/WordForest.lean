import Paper4.Peeling
import Paper4.EdgeCount

/-!
# Paper 4: counting labels, and trees near a mark (Section 7.3)

Every row has a label with the identity motion. The other labels are the letters of a free group. We first compare the number of
points with the numbers of sources and targets, statement (36). Now suppose that different short words take a point `x₀` to
different points. Then the part of the graph that short words reach from `x₀` has no cycles. This follows from (36) and from
Lemma 4 for the free group that acts on itself.
-/

namespace Paper4

open scoped Classical

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] {S : Set Z} {row : ι → J} {s : ι → Γ} {idl : J → ι}

/-- The letter of a label. The labels `idl j` of the identity motions have the empty word. -/
noncomputable def lab (row : ι → J) (idl : J → ι) (i : ι) : FreeGroup ι := if i = idl (row i) then 1 else FreeGroup.of i

theorem lift_lab (hs : ∀ j, s (idl j) = 1) (i : ι) : FreeGroup.lift s (lab row idl i) = s i := by
  rw [lab]
  split_ifs with h
  · rw [_root_.map_one, h, hs]
  · exact FreeGroup.lift_apply_of

variable [Fintype ι]

/-- The labels that lead from the sources in `X₀` to the targets in `E₀`, as pairs of a source and a label. -/
noncomputable def incs (row : ι → J) (s : ι → Γ) (X₀ : Finset Z) (E₀ : Finset (J × Z)) : Finset (Z × ι) :=
  (X₀ ×ˢ (Finset.univ : Finset ι)).filter fun e => (row e.2, s e.2 • e.1) ∈ E₀

theorem mem_incs {X₀ : Finset Z} {E₀ : Finset (J × Z)} {e : Z × ι} :
    e ∈ incs row s X₀ E₀ ↔ e.1 ∈ X₀ ∧ (row e.2, s e.2 • e.1) ∈ E₀ := by
  simp [incs]

/-- The number of these labels, counted at the targets. -/
theorem sum_degIn (X₀ : Finset Z) (E₀ : Finset (J × Z)) : ∑ q ∈ E₀, degIn row s X₀ q = (incs row s X₀ E₀).card := by
  have h1 : (incs row s X₀ E₀).card = ∑ q ∈ E₀, ((incs row s X₀ E₀).filter fun e => (row e.2, s e.2 • e.1) = q).card :=
    Finset.card_eq_sum_card_fiberwise fun e he => (mem_incs.1 he).2
  rw [h1]
  refine Finset.sum_congr rfl fun q hq => ?_
  refine Finset.card_bij (fun i _ => ((s i)⁻¹ • q.2, i)) (fun i hi => ?_) (fun i _ i' _ h => (Prod.mk.inj h).2) ?_
  · obtain ⟨-, hi, hiX⟩ := Finset.mem_filter.1 hi
    have h2 : (row i, s i • (s i)⁻¹ • q.2) = q := by rw [smul_inv_smul, hi]
    exact Finset.mem_filter.2 ⟨mem_incs.2 ⟨hiX, by rw [h2]; exact hq⟩, h2⟩
  · rintro ⟨x, i⟩ he
    obtain ⟨he', heq⟩ := Finset.mem_filter.1 he
    have hx : x ∈ X₀ := (mem_incs.1 he').1
    have h2 : (s i)⁻¹ • q.2 = x := by
      rw [← heq]
      exact inv_smul_smul _ _
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, by rw [h2]; exact hx⟩, Prod.ext h2 rfl⟩
    rw [← heq]

/-- **Statement (36).** Let `Y` be the set of all points that belong to `X₀` or are coordinates of a target in `E₀`. If `i` identity
labels lead from `X₀` to `E₀`, then `|Y| ≤ |X₀| + |E₀| - i`. For the end of such a label has its coordinate in `X₀`. -/
theorem card_points_le (hs : ∀ j, s (idl j) = 1) (X₀ : Finset Z) (E₀ : Finset (J × Z)) :
    (X₀ ∪ E₀.image Prod.snd).card + ((incs row s X₀ E₀).filter fun e => e.2 = idl (row e.2)).card ≤ X₀.card + E₀.card := by
  have h1 : ((incs row s X₀ E₀).filter fun e => e.2 = idl (row e.2)).card ≤ (E₀.filter fun q => q.2 ∈ X₀).card := by
    refine Finset.card_le_card_of_injOn (fun e => (row e.2, e.1)) (fun e he => ?_) fun e he e' he' h => ?_
    · obtain ⟨he, hid⟩ := Finset.mem_filter.1 he
      obtain ⟨he1, he2⟩ := mem_incs.1 he
      have h2 : s e.2 • e.1 = e.1 := by rw [hid, hs, one_smul]
      rw [h2] at he2
      exact Finset.mem_filter.2 ⟨he2, he1⟩
    · have hid := (Finset.mem_filter.1 he).2
      have hid' := (Finset.mem_filter.1 he').2
      obtain ⟨h5, h6⟩ := Prod.mk.inj h
      exact Prod.ext h6 (by rw [hid, hid', h5])
  have h2 : X₀ ∪ E₀.image Prod.snd ⊆ X₀ ∪ (E₀.filter fun q => q.2 ∉ X₀).image Prod.snd := by
    refine Finset.union_subset Finset.subset_union_left fun y hy => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    by_cases h : q.2 ∈ X₀
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, h⟩))
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 : ((E₀.filter fun q => q.2 ∉ X₀).image Prod.snd).card ≤ (E₀.filter fun q => q.2 ∉ X₀).card := Finset.card_image_le
  have h5 := Finset.card_filter_add_card_filter_not (s := E₀) fun q : J × Z => q.2 ∈ X₀
  omega

/-- **Trees near `x₀`.** The points of the graph are reached from `x₀` by words in `W₀`, and words in `W` are determined by the images
of `x₀`. So every point has its own word, and the labels other than the identity labels become edges of the free group. By Lemma 4
there are fewer edges than points, and (36) gives the count. -/
theorem isForest_of_words (hs : ∀ j, s (idl j) = 1) {E : Finset (J × Z)} {x₀ : Z}
    {W₀ W : Set (FreeGroup ι)} (hW : W₀ ⊆ W) (hW' : ∀ i, ∀ g ∈ W₀, lab row idl i * g ∈ W)
    (hU : ∀ g ∈ W, ∀ g' ∈ W, FreeGroup.lift s g • x₀ = FreeGroup.lift s g' • x₀ → g = g')
    (hE : ∀ q ∈ E, ∃ g ∈ W₀, FreeGroup.lift s g • x₀ = q.2)
    (hN : ∀ x ∈ nbhd S row s E, ∃ g ∈ W₀, FreeGroup.lift s g • x₀ = x) : IsForest S row s E := by
  intro E₀ hE₀ hne X₀ hX₀
  rw [sum_degIn]
  -- the points and their words
  have hpts : ∀ z ∈ X₀ ∪ E₀.image Prod.snd, ∃ g, g ∈ W₀ ∧ FreeGroup.lift s g • x₀ = z := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact hN z (hX₀ hz)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
      exact hE q (hE₀ hq)
  choose! γ hγ hγ' using hpts
  -- the labels other than the identity labels
  have h1 : ((incs row s X₀ E₀).filter fun e => ¬e.2 = idl (row e.2)).card < (X₀ ∪ E₀.image Prod.snd).card := by
    refine card_edges_lt_of_words (step := fun i x => s i • x) (γ := γ) ((hne.image _).mono Finset.subset_union_right)
      (fun z hz z' hz' h => by rw [← hγ' z hz, ← hγ' z' hz', h]) fun e he => ?_
    obtain ⟨he, hid⟩ := Finset.mem_filter.1 he
    obtain ⟨hx, hy⟩ := mem_incs.1 he
    have hx' : e.1 ∈ X₀ ∪ E₀.image Prod.snd := Finset.mem_union_left _ hx
    have hy' : s e.2 • e.1 ∈ X₀ ∪ E₀.image Prod.snd := Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hy, rfl⟩)
    refine ⟨hx', hy', ?_⟩
    have h2 : lab row idl e.2 = FreeGroup.of e.2 := if_neg hid
    rw [← h2]
    refine hU _ (hW (hγ _ hy')) _ (hW' e.2 _ (hγ _ hx')) ?_
    rw [hγ' _ hy', _root_.map_mul, mul_smul, hγ' _ hx', lift_lab hs]
  have h2 := card_points_le (row := row) (idl := idl) hs X₀ E₀
  have h3 := Finset.card_filter_add_card_filter_not (s := incs row s X₀ E₀) fun e : Z × ι => e.2 = idl (row e.2)
  omega

end Paper4
