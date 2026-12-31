import Paper2.FiniteSplit
import Paper2.Graph

/-!
# The indexed clopens of a block construction (§10.4)

Split the source into the prescribed atom values and use the false
matching to transport their labels. The extra sheet has label none.
-/

open Classical Filter
namespace Paper2

/-- The piece label is constant on the designated matching and locally
constant on the whole space. The pieces of value zero may be empty. -/
theorem block_pieces {V Q : Type} [TopologicalSpace V] [AddCommMonoid Q]
    {μ : Set V → Q} {X Y Z : Set V} {d t : ℕ} [NeZero d]
    (ι : BoxCone t d →+ Q) (h : Pairing.Splitting μ) (G : Graph V Bool)
    (hx : G.left = X) (ha : ∀ i, G.active i = X ∪ Y)
    (hy : ∀ i, G.turn i '' X = Y)
    (hp : ∀ i U, IsClopen U → μ (G.turn i '' U) = μ U)
    (hY : IsClopen Y) (hZ : IsClopen Z) (hd : Disjoint Y Z) (hu : Xᶜ = Y ∪ Z)
    (he : μ X = ι (BoxCone.total t d)) :
    ∃ (A B : Fin d → Set V) (piece : V → Option ℕ),
      (∀ j, IsClopen (A j)) ∧ (∀ j, IsClopen (B j)) ∧
      (∀ j, A j ⊆ X) ∧ (∀ j, B j ⊆ Y) ∧
      (∀ j, μ (A j) = ι (BoxCone.atom t j)) ∧
      (∀ j, μ (B j) = ι (BoxCone.atom t j)) ∧
      IsLocallyConstant piece ∧ (∀ x, piece x = none ↔ x ∈ Z) ∧
      (∀ x j, piece x = some j → j < d) ∧
      (∀ x, x ∈ X ∪ Y → piece (G.turn false x) = piece x) ∧
      ∀ x (j : Fin d), piece x = some j.val ↔ x ∈ A j ∪ B j := by
  have hX : IsClopen X := hx ▸ G.left_clopen
  obtain ⟨A, ca, da, ua, va⟩ := h.split_family hX (fun j : Fin d => ι (BoxCone.atom t j))
    (by rw [← map_sum, BoxCone.sum_atoms, he])
  have sa (j) : A j ⊆ X := ua ▸ Set.subset_iUnion A j
  let f := G.turn false
  let B (j) := f '' A j
  have sb (j) : B j ⊆ Y := (hy false) ▸ Set.image_mono (sa j)
  have vb (j) : μ (B j) = ι (BoxCone.atom t j) := (hp false _ (ca j)).trans (va j)
  have cb (j) : IsClopen (B j) := by
    rw [← Set.inter_eq_self_of_subset_right (sb j)]
    exact hY.inter ⟨f.isClosedMap _ (ca j).1, f.isOpenMap _ (ca j).2⟩
  have dxy : Disjoint X Y := by
    apply Set.disjoint_left.mpr
    rintro x hx' hy'
    rw [← hy false] at hy'
    obtain ⟨y, h₁, rfl⟩ := hy'
    have hc := G.changes false y (by rw [ha]; exact Or.inl h₁)
    rw [hx] at hc
    exact (hc.mp hx') h₁
  let C (j) := A j ∪ B j
  have uc : (⋃ j, C j) = X ∪ Y := by
    unfold C B
    rw [Set.iUnion_union_distrib, ← Set.image_iUnion, ua]
    exact congrArg (X ∪ ·) (hy false)
  have dc : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x (hi | hi) (hj | hj)
    · exact Set.disjoint_left.mp (da hij) hi hj
    · exact Set.disjoint_left.mp dxy (sa i hi) (sb j hj)
    · exact Set.disjoint_left.mp dxy (sa j hj) (sb i hi)
    · obtain ⟨y, h₁, rfl⟩ := hi
      obtain ⟨z, h₂, he⟩ := hj
      exact Set.disjoint_left.mp (da hij) h₁ (f.injective he ▸ h₂)
  let piece (x : V) := if h : ∃ j, x ∈ C j then some h.choose.val else none
  have lab (x) (j : Fin d) : piece x = some j.val ↔ x ∈ C j := by
    unfold piece
    split
    · rename_i h
      constructor
      · intro he
        have e : h.choose = j := Fin.ext (Option.some.inj he)
        exact e ▸ h.choose_spec
      · intro hj
        have e : h.choose = j := by
          by_contra hn
          exact Set.disjoint_left.mp (dc hn) h.choose_spec hj
        rw [e]
    · rename_i h
      exact iff_of_false (by simp) (fun hj => h ⟨j, hj⟩)
  have unlabeled (x) : piece x = none ↔ x ∈ Z := by
    have hc : (∃ j, x ∈ C j) ↔ x ∈ X ∪ Y := by rw [← Set.mem_iUnion, uc]
    have hx' : x ∉ X ↔ x ∈ Y ∪ Z := by
      change x ∈ Xᶜ ↔ _
      rw [hu]
    constructor
    · intro he
      have hn : x ∉ X ∪ Y := by
        intro hxy
        obtain ⟨j, hj⟩ := hc.mpr hxy
        exact Option.some_ne_none _ (((lab x j).mpr hj).symm.trans he)
      exact (hx'.mp fun a => hn (.inl a)).resolve_left fun b => hn (.inr b)
    · intro hz
      have hn : ¬ ∃ j, x ∈ C j := fun he =>
        (hc.mp he).elim (hx'.mpr (.inr hz)) (Set.disjoint_left.mp hd.symm hz)
      exact dite_eq_right hn
  refine ⟨A, B, piece, ca, cb, sa, sb, va, vb, ?_, unlabeled, ?_, ?_, lab⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases hx : x ∈ X ∪ Y
    · rw [← uc] at hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      filter_upwards [((ca j).union (cb j)).2.mem_nhds hj] with y hy
      exact ((lab y j).mpr hy).trans ((lab x j).mpr hj).symm
    · have hz : x ∈ Z := (unlabeled x).mp (dite_eq_right (by
        rintro ⟨j, hj⟩
        exact hx (uc ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)))
      filter_upwards [hZ.2.mem_nhds hz] with y hy
      exact ((unlabeled y).mpr hy).trans ((unlabeled x).mpr hz).symm
  · intro x j he
    unfold piece at he
    split at he
    · rename_i h
      exact Option.some.inj he ▸ h.choose.isLt
    · contradiction
  · intro x hxy
    rw [← uc] at hxy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxy
    rw [(lab x j).mpr hj, lab]
    rcases hj with hj | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨x, hj, rfl⟩
    · change f (f y) ∈ C j
      rw [show f (f y) = y from G.invol false y]
      exact Or.inl hy

end Paper2

