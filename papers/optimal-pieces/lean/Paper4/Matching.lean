import Paper1.Paper
import Paper1.Copies
import Paper1.Ordinary
import Paper4.Rows

/-!
# Paper 4: the two matching principles (Section 4.1)

The sources are the points of a set `S`, the targets of row `j` are the points of a set `T j`. A label `i`
in row `row i` joins `x ∈ S` to `s i • x` when this point belongs to `T (row i)`.
-/

namespace Paper4

open Topology Paper1

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z]

/-- **A perfect matching with labels.** The sets `P i` partition the sources, and for each `j` the images
`s i • P i` with `row i = j` partition the targets of row `j`. -/
structure IsRowMatching (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (P : ι → Set Z) : Prop where
  subset : ∀ i, P i ⊆ S
  source : ∀ x ∈ S, ∃! i, x ∈ P i
  maps : ∀ i, ∀ x ∈ P i, s i • x ∈ T (row i)
  target : ∀ j, ∀ y ∈ T j, ∃! i, row i = j ∧ (s i)⁻¹ • y ∈ P i

theorem IsRowMatching.isSolution {B : Set Z} {row : ι → J} {s : ι → Γ} {P : ι → Set Z}
    (h : IsRowMatching B (fun _ => B) row s P) : IsSolution B row s P where
  subset := h.subset
  disjoint x _ _ hi hi' := (h.source x (h.subset _ hi)).unique hi hi'
  maps := h.maps
  target := h.target
  cover x hx := (h.source x hx).exists

/-- **The expansion condition (7)** with the factor `a`, on both sides. A finite set that contains all
neighbors of a finite set of `n` vertices has at least `a n` elements. For `a = 1` this is the condition of ordinary Hall. -/
structure Expands (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (a : ℝ) : Prop where
  source : ∀ (E : Finset Z) (Y : Finset (J × Z)), (∀ x ∈ E, x ∈ S) →
    (∀ x ∈ E, ∀ i, s i • x ∈ T (row i) → (row i, s i • x) ∈ Y) → a * (E.card : ℝ) ≤ Y.card
  target : ∀ (F : Finset (J × Z)) (X : Finset Z), (∀ q ∈ F, q.2 ∈ T q.1) →
    (∀ q ∈ F, ∀ i, row i = q.1 → (s i)⁻¹ • q.2 ∈ S → (s i)⁻¹ • q.2 ∈ X) → a * (F.card : ℝ) ≤ X.card

variable {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ}

/-- The points of each copy that are vertices. -/
def side (S : Set Z) (T : J → Set Z) : Sheet J → Set Z
  | none => S
  | some j => T j

/-- The vertices, as tagged points. -/
def vertices (S : Set Z) (T : J → Set Z) : Set (Sheet J × Z) := {p | p.2 ∈ side S T p.1}

/-- The incidence graph of sources and targets. -/
def rowGraph (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) : SimpleGraph (Sheet J × Z) :=
  SimpleGraph.fromRel fun p q => p.1 = Sheet.source ∧ p.2 ∈ S ∧
    ∃ i, s i • p.2 ∈ T (row i) ∧ q = (Sheet.target (row i), s i • p.2)

theorem rowGraph_adj {p q : Sheet J × Z} : (rowGraph S T row s).Adj p q ↔
    (p.1 = Sheet.source ∧ p.2 ∈ S ∧ ∃ i, s i • p.2 ∈ T (row i) ∧ q = (Sheet.target (row i), s i • p.2)) ∨
      (q.1 = Sheet.source ∧ q.2 ∈ S ∧ ∃ i, s i • q.2 ∈ T (row i) ∧
        p = (Sheet.target (row i), s i • q.2)) := by
  unfold rowGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨h1, _, i, _, h2⟩ | ⟨h1, _, i, _, h2⟩ <;>
  · rw [h2] at h1
    exact Sheet.target_ne _ h1

theorem rowGraph_bip {p q : Sheet J × Z} (h : (rowGraph S T row s).Adj p q) :
    p ∈ {p : Sheet J × Z | p.1 = Sheet.source} ↔ q ∉ {p : Sheet J × Z | p.1 = Sheet.source} := by
  simp only [Set.mem_setOf_eq]
  rcases rowGraph_adj.1 h with ⟨h1, _, i, _, rfl⟩ | ⟨h1, _, i, _, rfl⟩
  · exact ⟨fun _ => Sheet.target_ne _, fun _ => h1⟩
  · exact ⟨fun h2 => absurd h2 (Sheet.target_ne _), fun h2 => absurd h1 h2⟩

theorem rowGraph_mem {p q : Sheet J × Z} (h : (rowGraph S T row s).Adj p q) : q ∈ vertices S T := by
  rcases rowGraph_adj.1 h with ⟨_, _, i, h3, rfl⟩ | ⟨h1, h2, _⟩
  · exact h3
  · obtain ⟨a, x⟩ := q
    change a = Sheet.source at h1
    subst h1
    exact h2

theorem rowGraph_finite [Finite ι] (p : Sheet J × Z) : {q | (rowGraph S T row s).Adj p q}.Finite := by
  refine (((Set.finite_range fun i => ((Sheet.target (row i) : Sheet J), s i • p.2)).union
    (Set.finite_range fun i => ((Sheet.source : Sheet J), (s i)⁻¹ • p.2)))).subset fun q hq => ?_
  rcases rowGraph_adj.1 hq with ⟨_, _, i, _, rfl⟩ | ⟨h1, _, i, _, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, Prod.ext h1.symm (inv_smul_smul _ _)⟩

/-- The expansion condition in the terms of Paper 1. -/
theorem Expands.hallOn {η : ℝ} (h : Expands S T row s (1 + η)) :
    HallOn (rowGraph S T row s) (vertices S T) η := by
  classical
  intro E Y hE hY
  -- the sources in `E` and the targets in `Y`
  let toT : J × Z ↪ Sheet J × Z := ⟨fun q => (Sheet.target q.1, q.2), fun q q' e =>
    Prod.ext (Sheet.target_inj (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2⟩
  let toS : Z ↪ Sheet J × Z := ⟨fun x => (Sheet.source, x), fun x x' e => (Prod.ext_iff.1 e).2⟩
  have hsplit : ∀ A : Finset (Sheet J × Z), (A.card : ℝ) =
      ((A.preimage toS toS.injective.injOn).card : ℝ) + (A.preimage toT toT.injective.injOn).card := by
    intro A
    have h1 : A = (A.preimage toS toS.injective.injOn).map toS ∪
        (A.preimage toT toT.injective.injOn).map toT := by
      ext ⟨a, x⟩
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage]
      constructor
      · intro ha
        obtain h | ⟨j, h⟩ := Sheet.eq_source_or a
        · subst h
          exact Or.inl ⟨x, ha, rfl⟩
        · subst h
          exact Or.inr ⟨(j, x), ha, rfl⟩
      · rintro (⟨x', hx', e⟩ | ⟨q, hq, e⟩)
        · rwa [e] at hx'
        · rwa [e] at hq
    have h2 : Disjoint ((A.preimage toS toS.injective.injOn).map toS)
        ((A.preimage toT toT.injective.injOn).map toT) := by
      rw [Finset.disjoint_left]
      rintro _ ha hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨q, _, e⟩ := Finset.mem_map.1 hb
      exact Sheet.target_ne _ (congrArg Prod.fst e)
    conv_lhs => rw [h1]
    rw [Finset.card_union_of_disjoint h2, Finset.card_map, Finset.card_map]
    push_cast
    rfl
  rw [hsplit E, hsplit Y]
  have h1 := h.source (E.preimage toS toS.injective.injOn) (Y.preimage toT toT.injective.injOn)
    (fun x hx => hE _ (Finset.mem_preimage.1 hx)) (fun x hx i hi => by
      have hxE := Finset.mem_preimage.1 hx
      have h2 : (rowGraph S T row s).Adj (toS x) (toT (row i, s i • x)) :=
        rowGraph_adj.2 (Or.inl ⟨rfl, hE _ hxE, i, hi, rfl⟩)
      exact Finset.mem_preimage.2 (hY _ hxE _ (rowGraph_mem h2) h2))
  have h2 := h.target (E.preimage toT toT.injective.injOn) (Y.preimage toS toS.injective.injOn)
    (fun q hq => hE _ (Finset.mem_preimage.1 hq)) (fun q hq i hi hx => by
      have hqE := Finset.mem_preimage.1 hq
      have hqT : q.2 ∈ T q.1 := hE _ hqE
      have h2 : (rowGraph S T row s).Adj (toT q) (toS ((s i)⁻¹ • q.2)) := by
        refine rowGraph_adj.2 (Or.inr ⟨rfl, hx, i, ?_, ?_⟩)
        · change s i • (s i)⁻¹ • q.2 ∈ T (row i)
          rw [smul_inv_smul, hi]
          exact hqT
        · change (Sheet.target q.1, q.2) = (Sheet.target (row i), s i • (s i)⁻¹ • q.2)
          rw [smul_inv_smul, hi]
      exact Finset.mem_preimage.2 (hY _ hqE _ (rowGraph_mem h2) h2))
  linarith

/-- Reading the labels of a perfect matching at the sources. -/
theorem exists_rowMatching {m : Sheet J × Z → Sheet J × Z}
    (hm : IsMatchingOn (rowGraph S T row s) (vertices S T) m) :
    ∃ P : ι → Set Z, IsRowMatching S T row s P := by
  classical
  have h1 : ∀ x ∈ S, ∃ i, s i • x ∈ T (row i) ∧ m (Sheet.source, x) = (Sheet.target (row i), s i • x) := by
    intro x hx
    rcases rowGraph_adj.1 (hm.adj (Sheet.source, x) hx) with ⟨_, _, i, h3, h4⟩ | ⟨_, _, i, _, h4⟩
    · exact ⟨i, h3, h4⟩
    · exact absurd (congrArg Prod.fst h4).symm (Sheet.target_ne _)
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun x hx => ?_, fun i => isEmptyElim i,
      fun j y hy => ?_⟩
    · obtain ⟨i, _⟩ := h1 x hx
      exact isEmptyElim i
    · rcases rowGraph_adj.1 (hm.adj (Sheet.target j, y) hy) with ⟨_, _, i, _⟩ | ⟨_, _, i, _⟩ <;>
      exact isEmptyElim i
  choose! c hc hmc using h1
  refine ⟨fun i => {x | x ∈ S ∧ c x = i}, fun i x hx => hx.1, fun x hx => ⟨c x, ⟨hx, rfl⟩,
    fun i hi => hi.2.symm⟩, ?_, ?_⟩
  · rintro i x ⟨hx, rfl⟩
    exact hc x hx
  · intro j y hy
    have hv : (Sheet.target j, y) ∈ vertices S T := hy
    have h2 : ∃ x ∈ S, m (Sheet.target j, y) = (Sheet.source, x) := by
      rcases rowGraph_adj.1 (hm.adj _ hv) with ⟨h3, _⟩ | ⟨h3, h4, _⟩
      · exact absurd h3 (Sheet.target_ne j)
      · exact ⟨_, h4, Prod.ext h3 rfl⟩
    obtain ⟨x, hx, hxy⟩ := h2
    have h3 : (Sheet.target (row (c x)), s (c x) • x) = ((Sheet.target j : Sheet J), y) := by
      rw [← hmc x hx, ← hxy, hm.invol _ hv]
    have h4 : row (c x) = j := Sheet.target_inj (congrArg Prod.fst h3)
    have h5 : s (c x) • x = y := congrArg Prod.snd h3
    refine ⟨c x, ⟨h4, ?_⟩, ?_⟩
    · rw [← h5, inv_smul_smul]
      exact ⟨hx, rfl⟩
    · rintro i ⟨h6, h7, h8⟩
      have h9 : m (Sheet.source, (s i)⁻¹ • y) = (Sheet.target j, y) := by
        rw [hmc _ h7, h8, h6, smul_inv_smul]
      have h10 : ((Sheet.source : Sheet J), (s i)⁻¹ • y) = (Sheet.source, x) := by
        have hv' : ((Sheet.source : Sheet J), (s i)⁻¹ • y) ∈ vertices S T := h7
        rw [← hm.invol _ hv', h9, hxy]
      have h11 : (s i)⁻¹ • y = x := congrArg Prod.snd h10
      rw [← h11]
      exact h8.symm

/-- **Ordinary Hall** for finitely many labels, on any set of sources and targets. -/
theorem ordinaryHall [Finite ι] (h : Expands S T row s 1) : ∃ P : ι → Set Z, IsRowMatching S T row s P := by
  classical
  have h0 : HallOn (rowGraph S T row s) (vertices S T) 0 := Expands.hallOn (by simpa using h)
  have hall : ∀ A ⊆ vertices S T, Hall (rowGraph S T row s) A := by
    intro A hA E hE
    have hfin : {y | ∃ x ∈ E, (rowGraph S T row s).Adj x y}.Finite := by
      have e : {y | ∃ x ∈ E, (rowGraph S T row s).Adj x y} = ⋃ x ∈ E, {y | (rowGraph S T row s).Adj x y} := by
        ext y; simp
      rw [e]
      exact E.finite_toSet.biUnion fun x _ => rowGraph_finite x
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have h1 := h0 E hfin.toFinset (fun x hx => hA (hE x hx))
      fun x hx y _ hxy => hfin.mem_toFinset.2 ⟨x, hx, hxy⟩
    simpa using h1
  obtain ⟨m, hm⟩ := exists_matching_of_hall_both (G := rowGraph S T row s) (W := vertices S T)
    (A := {p | p.1 = Sheet.source ∧ p.2 ∈ S}) (fun a _ => rowGraph_finite a)
    (fun x y h => rowGraph_mem h) (by
      rintro ⟨a, x⟩ ⟨h1, h2⟩
      change a = Sheet.source at h1
      subst h1
      exact h2) (fun x y hxy => by
      have h1 := rowGraph_bip hxy
      constructor
      · rintro ⟨h2, _⟩ ⟨h3, _⟩
        exact h1.1 h2 h3
      · intro h2
        have h4 : x.1 = Sheet.source := h1.2 fun h3 => h2 ⟨h3, by
          have h5 := rowGraph_mem hxy
          obtain ⟨a, y⟩ := y
          change a = Sheet.source at h3
          subst h3
          exact h5⟩
        refine ⟨h4, ?_⟩
        have h5 := rowGraph_mem hxy.symm
        obtain ⟨a, x⟩ := x
        change a = Sheet.source at h4
        subst h4
        exact h5) (hall _ (by
      rintro ⟨a, x⟩ ⟨h1, h2⟩
      change a = Sheet.source at h1
      subst h1
      exact h2)) (hall _ Set.diff_subset)
  exact exists_rowMatching hm

end Paper4
