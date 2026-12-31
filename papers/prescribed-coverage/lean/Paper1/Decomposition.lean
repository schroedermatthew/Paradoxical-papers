import Paper1.Paper
import Paper1.Copies

/-!
# Paper 1: clopen decompositions from expansion (Section 8.1)
-/

namespace Paper1

open Topology

variable {Γ X J : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [ContinuousConstSMul Γ X]

/-- **The labels of Section 8.1.** The label with the move `s` and the tag `j` sends the point `x` of
the source copy to the point `s • x` of the target copy `j`. -/
def moveLabel (S : Finset Γ) (i : S × J) : PartialHomeomorph (Sheet J × X) (Sheet J × X) where
  toFun p := (Sheet.target i.2, (i.1 : Γ) • p.2)
  invFun p := (Sheet.source, (i.1 : Γ)⁻¹ • p.2)
  source := {p | p.1 = Sheet.source}
  target := {p | p.1 = Sheet.target i.2}
  map_source' _ _ := rfl
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨_, x⟩ rfl
    exact Prod.ext rfl (inv_smul_smul _ _)
  right_inv' := by
    rintro ⟨_, x⟩ rfl
    exact Prod.ext rfl (smul_inv_smul _ _)
  continuousOn_toFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn
  continuousOn_invFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn

theorem labelGraph_moveLabel (S : Finset Γ) :
    labelGraph (moveLabel (J := J) (X := X) S) = copyGraph J S := by
  have key : ∀ p q : Sheet J × X,
      (∃ i, p ∈ (moveLabel (J := J) (X := X) S i).source ∧ moveLabel S i p = q) ↔
        p.1 = Sheet.source ∧ q.1 ≠ Sheet.source ∧ ∃ s ∈ S, s • p.2 = q.2 := by
    intro p q
    constructor
    · rintro ⟨⟨s, j⟩, hp, rfl⟩
      exact ⟨hp, Sheet.target_ne j, s, s.2, rfl⟩
    · rintro ⟨h1, h2, s, hs, h3⟩
      obtain h | ⟨j, hj⟩ := Sheet.eq_source_or q.1
      · exact absurd h h2
      · exact ⟨(⟨s, hs⟩, j), h1, Prod.ext hj.symm h3⟩
  ext p q
  unfold labelGraph copyGraph
  rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key]

/-- The label lists are constant on each copy. -/
theorem moveLabel_LS [Finite J] (S : Finset Γ) : LS (moveLabel (J := J) (X := X) S) := by
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  have h : ∀ᶠ u : Sheet J × X in 𝓝 v, u.1 = v.1 :=
    continuous_fst.continuousAt.eventually ((isOpen_discrete {v.1}).mem_nhds rfl)
  filter_upwards [h] with u hu
  ext ⟨i, _ | _⟩
  · change u.1 = Sheet.target i.2 ↔ v.1 = Sheet.target i.2
    rw [hu]
  · change u.1 = Sheet.source ↔ v.1 = Sheet.source
    rw [hu]

/-- **Section 8.1.** A group acts by homeomorphisms on a countable regular Hausdorff space. There are
`m ≥ 2` copies, `1 ∈ S`, and every finite set `F` has at least `2 m |F|` images under the inverses of
the moves in `S`. Then `X` has a decomposition into `m` copies with clopen pieces and moves in `S`. This is
Theorem A for the copies. -/
theorem clopen_decomposition [Fintype J] [T2Space X] [RegularSpace X] [Countable X] {S : Finset Γ}
    (h1 : (1 : Γ) ∈ S) (hJ : 2 ≤ Fintype.card J)
    (hS : ∀ F Z : Finset X, (∀ z ∈ F, ∀ s ∈ S, s⁻¹ • z ∈ Z) →
      2 * Fintype.card J * F.card ≤ Z.card) :
    ∃ P : Γ → J → Set X, IsDecomposition S P ∧ ∀ s j, IsClopen (P s j) := by
  classical
  have hHall : HallMargin (labelGraph (moveLabel (J := J) (X := X) S)) {p | p.1 = Sheet.source} 1 := by
    intro E _
    rw [labelGraph_moveLabel]
    have hfin : {y | ∃ x ∈ E, (copyGraph J S : SimpleGraph (Sheet J × X)).Adj x y}.Finite := by
      have e : {y | ∃ x ∈ E, (copyGraph J S : SimpleGraph (Sheet J × X)).Adj x y} =
          ⋃ x ∈ E, {y | (copyGraph J S : SimpleGraph (Sheet J × X)).Adj x y} := by
        ext y
        simp
      rw [e]
      exact E.finite_toSet.biUnion fun x _ => copyGraph_locFinite S x
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact hallOn_copyGraph h1 hJ hS E hfin.toFinset (fun _ _ => Set.mem_univ _)
      fun x hx y _ hxy => hfin.mem_toFinset.2 ⟨x, hx, hxy⟩
  -- Theorem A with Hall margin 1
  obtain ⟨P, hP, hsource, htarget⟩ := theoremA (A := {p : Sheet J × X | p.1 = Sheet.source})
    (moveLabel (J := J) (X := X) S) (fun _ p (hp : p.1 = Sheet.source) => hp)
    (fun i p (hp : p.1 = Sheet.target i.2) (h : p.1 = Sheet.source) =>
      Sheet.target_ne i.2 (hp.symm.trans h)) (moveLabel_LS S) one_pos hHall
  let Q : Γ → J → Set X := fun s j => {x | ∃ hs : s ∈ S, (Sheet.source, x) ∈ P (⟨s, hs⟩, j)}
  have hQ : ∀ s (hs : s ∈ S) j x, x ∈ Q s j ↔ (Sheet.source, x) ∈ P (⟨s, hs⟩, j) :=
    fun s hs j x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
  refine ⟨Q, ⟨fun x => ?_, fun j z => ?_⟩, fun s j => ?_⟩
  · -- the label at a source point
    obtain ⟨⟨s, j⟩, ht, hu⟩ := hsource (Sheet.source, x) rfl
    refine ⟨(s, j), ⟨s.2, (hQ _ s.2 _ _).2 ht⟩, ?_⟩
    rintro ⟨g, i⟩ ⟨hg, hx⟩
    have h2 := hu (⟨g, hg⟩, i) ((hQ _ hg _ _).1 hx)
    exact Prod.ext (congrArg (fun y : S × J => (y.1 : Γ)) h2) (congrArg (fun y : S × J => y.2) h2)
  · -- the label at a target point
    obtain ⟨⟨s, i⟩, ⟨⟨a, x⟩, hp, e⟩, hu⟩ := htarget (Sheet.target j, z) (Sheet.target_ne j)
    have h2 : a = Sheet.source := (hP _).1 hp
    subst h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 e
    have h5 : i = j := Sheet.target_inj h3
    subst h5
    refine ⟨s, ⟨s.2, x, (hQ _ s.2 _ _).2 hp, h4⟩, ?_⟩
    rintro g ⟨hg, x', hx', e'⟩
    have h6 := hu (⟨g, hg⟩, i) ⟨(Sheet.source, x'), (hQ _ hg _ _).1 hx', Prod.ext rfl e'⟩
    exact congrArg (fun y : S × J => (y.1 : Γ)) h6
  · by_cases hs : s ∈ S
    · have e : Q s j = {x | (Sheet.source, x) ∈ P (⟨s, hs⟩, j)} := Set.ext (hQ s hs j)
      rw [e]
      exact (hP _).2.1.preimage (continuous_const.prodMk continuous_id)
    · have e : Q s j = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨h, _⟩ => hs h
      rw [e]
      exact isClopen_empty

end Paper1
